-- Prove2me | solution 1 for GlobalTheory.ClosedPol.pol_of_ker_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:59:54.800499+00:00
-- url     : https://prove2.me/submissions/7219eb29-962d-4bd7-9813-aa805930ddeb

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapDescends
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_bd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProperRelAmpleKTrivOfFieldExtension
import Definitions.hex_35.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolOfSecondQuotient
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ClosedPol_pol_pull
import Theorems.hex_8d.hex_b3.Thm_GlobalTheory_ClosedPol_lbIso_pull_comp
import Theorems.hex_bc.hex_38.Thm_GlobalTheory_AmpleDescent_proper_relAmple_kTriv_of_fieldExtension
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_3f.hex_7f.Thm_GlobalTheory_UU_IsCPMap_cancel
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ClosedPol
namespace GlobalTheory.ClosedPol
theorem _root_.solution {A k κ : Type} [CommRing A] [Field k] [Field κ] (a : A →+* k) (b : A →+* κ)
    (hab : RingHom.ker a = RingHom.ker b) (B : Over (Spec (CommRingCat.of A))) [GrpObj B] (hB : IsAbelianScheme B)
    {L : LB B.left} (hL : L.IsLB) (B' : Over (Spec (CommRingCat.of κ))) [GrpObj B'] {β : B'.left ⟶ B.left}
    (hβ : IsGrpPullback B' B (spMap b) β) {L' : LB B'.left} (hL' : L'.IsLB) (H : LBIso L' (L.pull β))
    (h : RelAmple B' L' ∧ KTriv B' L') :
    RelAmple ((Over.pullback (spMap a)).obj B) (L.pull (pullback.fst _ (spMap a))) ∧
      KTriv ((Over.pullback (spMap a)).obj B) (L.pull (pullback.fst _ (spMap a))) := by
  have hp : (RingHom.ker a).IsPrime := RingHom.ker_isPrime a
  let F := FractionRing (A ⧸ RingHom.ker a)
  let c : A →+* F := (algebraMap (A ⧸ RingHom.ker a) F).comp (Ideal.Quotient.mk _)
  have fac : ∀ {K : Type} [Field K] (d : A →+* K), RingHom.ker a = RingHom.ker d →
      ∃ i : F →+* K, spMap i ≫ spMap c = spMap d := fun {K} _ d hd => by
    have hi : Function.Injective (Ideal.Quotient.lift (RingHom.ker a) d (fun x hx => hd.le hx)) :=
      RingHom.lift_injective_of_ker_le_ideal _ _ hd.ge
    refine ⟨IsFractionRing.lift hi, ?_⟩
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    exact IsFractionRing.lift_algebraMap hi _
  have := hB.proper
  have := hB.smooth
  let B₀ := (Over.pullback (spMap c)).obj B
  have h₀ : IsGrpPullback B₀ B (spMap c) (pullback.fst _ _) := isGrpPullback_pullback B _
  have step : ∀ {K : Type} [Field K] (d : A →+* K) (i : F →+* K), spMap i ≫ spMap c = spMap d →
      ∀ (C : Over (Spec (CommRingCat.of K))) [GrpObj C] (g : C.left ⟶ B.left), IsGrpPullback C B (spMap d) g →
      ∃ ψ : C.left ⟶ B₀.left, IsGrpPullback C B₀ (spMap i) ψ ∧ ψ ≫ pullback.fst _ _ = g := fun d i e C _ g hg => by
    have w : g ≫ B.hom = (C.hom ≫ spMap i) ≫ spMap c := by rw [hg.1.w, Category.assoc, e]
    refine ⟨pullback.lift g _ w, h₀.cancel (hg.congr e.symm (pullback.lift_fst _ _ _).symm) (pullback.lift_snd _ _ _),
      pullback.lift_fst _ _ _⟩
  have L₀ : (L.pull (pullback.fst B.hom (spMap c))).IsLB := pull_isLB hL _
  obtain ⟨i, hi⟩ := fac a rfl
  obtain ⟨j, hj⟩ := fac b hab
  obtain ⟨ψ, hψ, eψ⟩ := step a i hi _ _ (isGrpPullback_pullback B (spMap a))
  obtain ⟨χ, hχ, eχ⟩ := step b j hj _ _ hβ
  have : IsProper B₀.hom := inferInstanceAs (IsProper (pullback.snd _ _))
  have : Smooth B₀.hom := inferInstanceAs (Smooth (pullback.snd _ _))
  have := (GlobalTheory.AmpleDescent.proper_relAmple_kTriv_of_fieldExtension F κ j B₀ B' χ hχ _ L' L₀ hL'
    (H.trans hL' (pull_isLB hL _) (pull_isLB L₀ _) (lbIso_pull_comp hL _ _ _ eχ))
    (MorphismProperty.of_isPullback hβ.1 hB.proper) h.1 h.2).2
  exact pol_pull hψ L₀ (pull_isLB hL _) (lbIso_pull_comp hL _ _ _ eψ) this
end GlobalTheory.ClosedPol
