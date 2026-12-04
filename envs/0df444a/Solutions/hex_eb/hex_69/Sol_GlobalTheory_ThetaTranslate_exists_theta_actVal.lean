-- Prove2me | solution 1 for GlobalTheory.ThetaTranslate.exists_theta_actVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:39:53.937779+00:00
-- url     : https://prove2.me/submissions/2dc149b8-86f8-4899-8cd7-68f91ab63ab1

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_1d.hex_42.Thm_GlobalTheory_ThetaTranslate_phiRel_smul
import Theorems.hex_9a.hex_9d.Thm_GlobalTheory_ThetaTranslate_phiRel_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_81.hex_7b.Thm_GlobalTheory_ThetaTranslate_exists_theta_smul
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_e5.hex_29.Thm_GlobalTheory_BoxTheta_exists_theta
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_2e.hex_cc.Thm_GlobalTheory_ThetaScalar_ActVal_isActOf
import Theorems.hex_51.hex_65.Thm_GlobalTheory_ThetaScalar_exists_actVal
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaScalar_exists_theta
import Theorems.hex_80.hex_5f.Thm_GlobalTheory_exists_linearEquiv_expandsF
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : Unif I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] {k : ℕ}
namespace GlobalTheory.ThetaTranslate
theorem _root_.solution (hG : GlobalFnsSt) (hK : KerPowSt) (hk : 1 ≤ k) (p : QkPt D.toPre F k)
    (x : TFK (R := R) F ⟶ A.A) (hx : QkToAkU U.toUnifPre F k p x)
    (w : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK R)))) (hw : w.IsGen)
    (v : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))) (hv : v.IsGen) :
    ∃ θ : ThetaGrp A.A A.L (k : ℤ) (TFK (R := R) F), θ.pt = x ∧
      ∀ (t t' : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := R) F))) (s s' : Fam D.toPre F k),
        U.toUnifPre.ExpandsF F k w t s → U.toUnifPre.ExpandsF F k w t' s' →
          (PhiRel D.toPre F k p v s s' ↔ ActVal θ t t') := by
  have : Subsingleton (TFK (R := R) F).left := inferInstanceAs (Subsingleton (PrimeSpectrum F))
  have : Nonempty (TFK (R := R) F).left := inferInstanceAs (Nonempty (PrimeSpectrum F))
  obtain ⟨hxk, hθ⟩ := hx w hw
  obtain ⟨θ₀, rfl⟩ := BoxTheta.exists_theta hK A hk x hxk
  obtain ⟨v₀, hv₀, H⟩ := hθ θ₀ rfl
  obtain ⟨c, hc, hcv⟩ := TWM.exists_ratio (F := F) D.toPre.P.isLB v hv v₀ hv₀ (fun _ _ _ => rfl)
  obtain ⟨θ, hpt, hs⟩ := exists_theta_smul θ₀ hc
  obtain ⟨e, he⟩ := exists_linearEquiv_expandsF hG U F hk w hw
  refine ⟨θ, hpt, fun t t' s s' ht ht' => ?_⟩
  obtain ⟨u, hu⟩ := exists_actVal A.isLB θ₀ t
  have a₁ := phiRel_smul hG p hv₀ hv hcv (H t u s (e u) ht ((he _ _).2 rfl) (hu.isActOf A.isLB))
  have a₂ := hs t u hu
  rw [← show e (c • (show SecOver (abelianBase A F) _ from u)) = c • e u from e.map_smul c u] at a₁
  rw [← (he _ _).1 ht']
  exact ⟨fun h => (e.injective (phiRel_unique hG p hv h a₁)).symm ▸ a₂,
    fun h => (ActVal.unique A.isLB h a₂).symm ▸ a₁⟩
end GlobalTheory.ThetaTranslate
