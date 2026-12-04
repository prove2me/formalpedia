-- Prove2me | solution 1 for GlobalTheory.TorsionExt.qkToAkU_iff_of_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:33.734238+00:00
-- url     : https://prove2.me/submissions/9cb305a3-7149-48df-a47f-4ad6328e2f7b

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfPush
import Definitions.hex_18.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaActs
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Theorems.hex_f2.hex_fb.Thm_GlobalTheory_TorsionExt_proportional_iff
import Theorems.hex_ba.hex_c3.Thm_GlobalTheory_TorsionExt_actVal_unique
import Theorems.hex_f4.hex_56.Thm_GlobalTheory_TorsionExt_exists_act
import Theorems.hex_23.hex_28.Thm_GlobalTheory_TorsionExt_qkToAk_iff
import Theorems.hex_98.hex_9d.Thm_GlobalTheory_TorsionExt_actVal_pull
import Theorems.hex_34.hex_ae.Thm_GlobalTheory_TorsionExt_exists_phiVal_pull
import Theorems.hex_e3.hex_a9.Thm_GlobalTheory_TorsionExt_expandsF_pull
import Theorems.hex_9e.hex_6e.Thm_GlobalTheory_FieldBaseChange_isExtension_famPull
import Theorems.hex_1b.hex_5b.Thm_GlobalTheory_ThetaAct_exists_act
import Theorems.hex_b2.hex_88.Thm_GlobalTheory_ThetaScalar_exists_theta_pull
import Theorems.hex_22.hex_c0.Thm_GlobalTheory_TorsionTheta_exists_theta_acts
import Theorems.hex_17.hex_a4.Thm_GlobalTheory_VVRank_exists_theta_pull
import Theorems.hex_80.hex_5f.Thm_GlobalTheory_exists_linearEquiv_expandsF
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_3c.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of_globalFns
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_79.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phi_unique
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.TorsionExt
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.TorsionExt
theorem _root_.solution (hG : GlobalFnsSt) (hK : KerPowSt) {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] (U : Unif I D A G) {E F : Type} [Field F] [Algebra (FractionRing R) F] [Field E]
    [Algebra (FractionRing R) E] [Algebra E F] [IsScalarTower (FractionRing R) E F] {k : ℕ} (hk : 1 ≤ k)
    {p : QkPt D.toPre E k} {p' : QkPt D.toPre F k} (hp : QkExt (algebraMap E F) p p') (x : TFK (R := R) E ⟶ A.A) :
    QkToAkU U.toUnifPre E k p x ↔ QkToAkU U.toUnifPre F k p' (fieldMap E F ≫ x) := by
  refine forall₂_congr fun w₀ hw₀ => ?_
  have hpow : (fieldMap (R := R) E F ≫ x) ^ k = fieldMap (R := R) E F ≫ x ^ k :=
    (map_pow (preHom (fieldMap (R := R) E F)) x k).symm
  by_cases hx : x ^ k = 1
  swap
  · refine iff_of_false (fun h => hx h.1) fun h => hx ?_
    have : Epi (fieldMap (R := R) E F).left := by
      have : Flat (fieldMap (R := R) E F).left := inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom (algebraMap E F))))
      have : Surjective (fieldMap (R := R) E F).left :=
        ⟨fun z => ⟨(default : PrimeSpectrum F), Subsingleton.elim (α := PrimeSpectrum E) _ _⟩⟩
      have : QuasiCompact (fieldMap (R := R) E F).left :=
        inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap E F))))
      exact Flat.epi_of_flat_of_surjective _
    have e : fieldMap (R := R) E F ≫ x ^ k = fieldMap (R := R) E F ≫ 1 :=
      hpow.symm.trans (h.1.trans (MonObj.comp_one _).symm)
    exact Over.OverMorphism.ext ((cancel_epi (fieldMap (R := R) E F).left).1 (congrArg (fun q => q.left) e))
  obtain ⟨θ, rfl, -⟩ := TorsionTheta.exists_theta_acts hK _ A E _ k hk x hx
  obtain ⟨θ', h₁, h₂⟩ := exists_theta_pull A.isLB (fieldMap (R := R) E F) θ
  obtain ⟨Θ, hΘ⟩ := exists_act θ
  obtain ⟨Θ', hΘ'⟩ := exists_act θ'
  obtain ⟨w, hw⟩ : ∃ w : Frm D.toPre E k p.g.b, w.IsGen := exists_gen_of_local D.toPre.P.L D.toPre.P.isLB _ _
  obtain ⟨w', hw', hww⟩ := exists_phiVal_pull hG hp hw
  obtain ⟨Φ, hΦ⟩ := phiFun_of_globalFns hG R I D E k hk p w hw
  obtain ⟨Φ', hΦ'⟩ := phiFun_of_globalFns hG R I D F k hk p' w' hw'
  have v := fun s => (phiRel_iff hG p w hw s _).1 ((hΦ s _).2 rfl)
  have v' := fun s => (phiRel_iff hG p' w' hw' s _).1 ((hΦ' s _).2 rfl)
  obtain ⟨e, he⟩ := exists_linearEquiv_expandsF hG U E hk w₀ hw₀
  obtain ⟨e', he'⟩ := exists_linearEquiv_expandsF hG U F hk w₀ hw₀
  have c : ∀ t, e' (abPull E F A k t) = famPull D.toPre E F hG k (e t) := fun t =>
    (he' _ _).1 (expandsF_pull U.toUnifPre hG ((he _ _).2 rfl))
  rw [← h₁]
  refine (qkToAk_iff hG e he hΘ hw v hx).trans (Iff.trans ?_
    (qkToAk_iff hG e' he' hΘ' hw' v' (by rw [h₁, hpow, hx, MonObj.comp_one])).symm)
  refine proportional_iff (isExtension_famPull D.toPre E F hG hk) _ _ _ _ (fun s => ?_)
    (fun s => phi_unique p' w' (v' _) (hww _ _ (v s)))
  obtain ⟨t, rfl⟩ := e.surjective s
  show e' (Θ' (e'.symm _)) = famPull D.toPre E F hG k (e (Θ (e.symm _)))
  rw [← c, ← c, e.symm_apply_apply, e'.symm_apply_apply]
  exact congrArg e' (actVal_unique (hΘ' _) (actVal_pull h₁ h₂ (hΘ t)))
end GlobalTheory.TorsionExt
