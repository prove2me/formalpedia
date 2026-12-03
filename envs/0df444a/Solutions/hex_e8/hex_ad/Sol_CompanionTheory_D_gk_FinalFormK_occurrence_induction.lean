-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.occurrence_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:02:03.08177+00:00
-- url     : https://prove2.me/submissions/d5cfc831-b4de-404f-a1b7-bf18eda56e67

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Theorems.hex_26.hex_26.Thm_CompanionTheory_D_gk_FinalFormK_inv_of_ds
import Theorems.hex_f5.hex_cc.Thm_CompanionTheory_D_gk_FinalFormK_schur_GM
import Theorems.hex_2b.hex_c0.Thm_CompanionTheory_D_gk_FinalFormK_inner_inv
import Theorems.hex_e0.hex_0c.Thm_CompanionTheory_D_gk_FinalFormK_cf_eq
import Theorems.hex_d1.hex_e8.Thm_CompanionTheory_D_gk_FinalFormK_exists_pr
import Theorems.hex_31.hex_8c.Thm_CompanionTheory_D_gk_FinalFormK_integrable_mul_coef
import Theorems.hex_31.hex_f9.Thm_CompanionTheory_D_gk_FinalFormK_kfin_sm
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution : OccStep := by
  classical
  intro k r X T m hX hσ hT hD hm ⟨y, hy, I, _, v, w, c, d, hK, hc⟩
  have := inv_of_ds hσ
  by_contra hne
  push Not at hne
  obtain ⟨e, he, hS⟩ := schur_GM hT
  let x : I → M X := fun i => Pi.single (d i) ⟨v i, kfin_sm hσ (hK i).1⟩
  have h0 : ∀ i, Integrable (cf X (c i) (w i) (x i)) haar ∧
      ∫ g : GM k r, cf X (c i) (w i) (x i) g * ⟪y, T.R.σ g.mat y⟫_ℂ ∂haar = 0 := fun i => by
    obtain ⟨hI, p, hp, hpx⟩ := exists_pr hX hD hm T (c i) (kfin_sm hσ (hK i).2) y
    refine ⟨hI _, ?_⟩
    rw [← hpx, hne p hp]
    simp
  have h1 : ∀ g : GM k r, ⟪y, T.R.σ g.mat y⟫_ℂ * star ⟪y, T.R.σ g.mat y⟫_ℂ =
      ∑ i, cf X (c i) (w i) (x i) g * ⟪y, T.R.σ g.mat y⟫_ℂ := fun g => by
    rw [← inner_inv, hc _ (g⁻¹).mem, mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cf_eq, Finset.sum_eq_single (d i) (fun j _ hj => by simp [x, Pi.single_eq_of_ne hj]) (by simp)]
    simp [x, mul_comm]
  have h2 := hS y y y y
  simp only [h1] at h2
  rw [integral_finsetSum _ fun i _ => integrable_mul_coef (h0 i).1 T y y] at h2
  simp only [(h0 _).2, Finset.sum_const_zero] at h2
  have := (div_eq_zero_iff.1 h2.symm).resolve_right (by exact_mod_cast he.ne')
  exact hy (inner_self_eq_zero.1 (mul_self_eq_zero.1 this))
end CompanionTheory.D.gk.FinalFormK
