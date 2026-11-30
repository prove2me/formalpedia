-- Prove2me | solution 1 for GlobalTheory.TorsionTranslate.exists_matching
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:18.041307+00:00
-- url     : https://prove2.me/submissions/4d0967b8-72b6-4aa9-8274-bed0fea7d9f5

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Theorems.hex_04.hex_4b.Thm_GlobalTheory_TorsionTranslate_exists_unit_lift
import Theorems.hex_98.hex_3a.Thm_GlobalTheory_TorsionTranslate_exists_ratio_gen
import Theorems.hex_13.hex_60.Thm_GlobalTheory_TorsionTranslate_exists_scale
import Theorems.hex_69.hex_16.Thm_GlobalTheory_TorsionTranslate_trans_fst
import Theorems.hex_69.hex_a4.Thm_GlobalTheory_TorsionTranslate_mono_fst
import Theorems.hex_c9.hex_15.Thm_GlobalTheory_TorsionTranslate_gw_trans
import Theorems.hex_95.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_chart_top
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
variable {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
open TorusInvariance
namespace GlobalTheory.TorsionTranslate
theorem _root_.solution [IsLocalRing R] [IsAdicComplete I R] (hI : I ≠ ⊤) {K : Type} [Fintype K] (ε : K → ℤ)
    (φ : K → (Spec (CommRingCat.of R) ⟶ D.toPre.P.A.left)) (φ' : K → (Spec (CommRingCat.of R) ⟶ G.left))
    (p : ∀ e : ℕ, K → (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))) ⟶ (thickObj R I e G).left))
    (hp : ∀ e k, p e k ≫ (U.gt e).pG.left = thick R I e ≫ φ k)
    (hp' : ∀ e k, p e k ≫ (fstG I e G).left = thick R I e ≫ φ' k) :
    ∃ (ν : LB.Gen (LB.LinComb D.toPre.P.L φ ε)) (ν' : LB.Gen (LB.LinComb U.LG.L φ' ε)), ν.IsGen ∧ ν'.IsGen ∧
      ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) (z : Z) (J) (N),
        Good D.toPre.P.L z J → Good U.LG.L z N →
        val ν (r ≫ thick R I e) z J = val ν' (r ≫ thick R I e) z N * ∏ k, wVal U e z J N (r ≫ p e k) ^ ε k := by
  obtain ⟨t, ht⟩ := DVR.exists_gen_of_local D.toPre.P.L D.toPre.P.isLB φ ε
  obtain ⟨t', ht'⟩ := DVR.exists_gen_of_local U.LG.L U.LG.isLB φ' ε
  obtain ⟨j₀, h₀⟩ := DVR.exists_chart_top D.toPre.P.L D.toPre.P.isLB φ ε
  obtain ⟨j₀', h₀'⟩ := DVR.exists_chart_top U.LG.L U.LG.isLB φ' ε
  choose ρ hρ using fun e => exists_ratio_gen (U.w e) (U.w_gen e) φ φ' (thick R I e) (p e) (hp e) (hp' e)
    t ht t' ht' j₀ h₀ j₀' h₀'
  have a₀ : ∀ s, s ∈ LB.wchart D.toPre.P.L φ j₀ := fun s => by rw [h₀]; trivial
  have a₀' : ∀ s, s ∈ LB.wchart U.LG.L φ' j₀' := fun s => by rw [h₀']; trivial
  obtain ⟨u, hu⟩ := exists_unit_lift I hI ρ (fun e z => by
    have c : ∀ k, thickTrans R I e ≫ p (e + 1) k = p e k ≫ thickMap R I e G := fun k => by
      have := mono_fst (I := I) (e + 1) G
      rw [← cancel_mono (fstG I (e + 1) G).left, Category.assoc, Category.assoc, hp', trans_fst, hp',
        ← Category.assoc, thickTrans_comp]
    have e₁ := hρ (e + 1) _ (thickTrans R I e) z j₀ j₀' (a₀ _) (a₀' _)
    have e₂ := hρ e _ (𝟙 _) z j₀ j₀' (a₀ _) (a₀' _)
    rw [thickTrans_comp] at e₁
    rw [Category.id_comp] at e₂
    refine mul_right_cancel (e₁.trans (Eq.trans (congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_)) e₂.symm))
    rw [c, Category.id_comp, gw_trans U e (p e k) z _ _
      ((congrArg (fun g => g z ∈ D.toPre.P.L.U (j₀ k)) (hp e k)).mpr (Set.mem_iInter.1 (a₀ _) k))
      ((congrArg (fun g => g z ∈ U.LG.L.U (j₀' k)) (hp' e k)).mpr (Set.mem_iInter.1 (a₀' _) k))])
  obtain ⟨ν, hν, vν⟩ := exists_scale t ht u
  refine ⟨ν, t', hν, ht', fun e Z r z J N hJ hN => ?_⟩
  rw [vν _ _ z J hJ, hu]
  refine (hρ e Z r z _ _ (hJ.mem φ _) (hN.mem φ' _)).trans (congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_))
  rw [wVal, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hp, hp']
end GlobalTheory.TorsionTranslate
