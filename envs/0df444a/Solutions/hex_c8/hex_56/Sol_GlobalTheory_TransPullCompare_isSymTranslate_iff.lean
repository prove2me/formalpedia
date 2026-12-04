-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.isSymTranslate_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:09.082836+00:00
-- url     : https://prove2.me/submissions/06ed019b-eb61-42a4-be42-b66cecf443a3

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_a7.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EndomorphismPullbackRigid
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
import Theorems.hex_cd.hex_a6.Thm_GlobalTheory_TransPullCompare_exists_rel_gen
import Theorems.hex_0a.hex_ef.Thm_GlobalTheory_TransPullCompare_exists_rel_iso
import Theorems.hex_ee.hex_96.Thm_GlobalTheory_TransPullCompare_Rel_isGen_iff
import Theorems.hex_32.hex_5a.Thm_GlobalTheory_TransPullCompare_Rel_twist_iff
import Theorems.hex_2d.hex_05.Thm_GlobalTheory_TransPullCompare_translPt_eq_transl
import Theorems.hex_7d.hex_97.Thm_GlobalTheory_TransPullCompare_pow_iff
import Theorems.hex_ff.hex_11.Thm_GlobalTheory_TransPullCompare_symVal_iff_corr
import Theorems.hex_50.hex_de.Thm_GlobalTheory_TransPullCompare_symVal_iff
import Theorems.hex_e8.hex_80.Thm_GlobalTheory_TransPullCompare_Rel_norm_iff
import Theorems.hex_52.hex_f6.Thm_GlobalTheory_TransPullCompare_exists_norm_neg
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PtTie GlobalTheory.IndefiniteRowSideFullHecke.EndomorphismPullbackRigid
open GlobalTheory GlobalTheory.TransPullCompare
variable {X : Scheme.{0}} {A : Over X}
variable [GrpObj A] [IsCommMonObj A] (L : RigLB A)
namespace GlobalTheory.TransPullCompare
theorem _root_.solution (N : ℕ) {T : Over X} (b : T ⟶ A) (s s' : LB.Sec (LPow A L.L (N : ℤ) T)) :
    IsSymTranslate L N b s s' ↔ Odd N ∧ IsSymAct A L N b s s' := by
  have hL := L.isLB
  constructor
  · rintro ⟨hN, hb, I, U, ⟨hI, -⟩, hU, hs, hp, hc⟩
    obtain ⟨α, h⟩ := exists_rel_gen (translPt_eq_transl b) U
    obtain ⟨ν, h'⟩ := exists_rel_gen rfl I
    have hα := h.isGen_iff.2 hU
    have hν := h'.isGen_iff.2 hI
    let θ : ThetaGrp A L.L N T := ⟨b, α, hα⟩
    exact ⟨hN, hb, θ, ⟨rfl, (pow_iff hL θ h hN.pos hb).2 hp, ν, hν,
      (symVal_iff_corr hL θ ν).2 ((symVal_iff hL θ h h' hν).2 hs)⟩, (h.twist_iff hL hα s s').2 hc⟩
  · rintro ⟨hN, hb, θ, ⟨rfl, hp, ν, hν, hs⟩, hc⟩
    obtain ⟨U, h⟩ := exists_rel_iso (translPt_eq_transl θ.pt) θ.φ
    obtain ⟨ν', hν', hv⟩ := exists_norm_neg (L := L) ν hν
    obtain ⟨I, h'⟩ := exists_rel_iso rfl ν'
    refine ⟨hN, hb, I, U, (h'.norm_iff hν').1 fun W t z J hJ => ?_, h.isGen_iff.1 θ.isGen,
      (symVal_iff hL θ h h' hν').1 fun W t v z J hJ => ?_, (pow_iff hL θ h hN.pos hb).1 hp,
      (h.twist_iff hL θ.isGen s s').1 hc⟩
    · rw [hv W t 1 z J hJ, mul_inv_cancel, zpow_neg, mul_inv_cancel]
    · rw [hv W t _ z J hJ, hv W t _ z J hJ, ← (symVal_iff_corr hL θ ν).1 hs W t v z J hJ, ← _root_.mul_assoc,
        mul_right_comm]
end GlobalTheory.TransPullCompare
