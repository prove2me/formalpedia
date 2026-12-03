-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.exists_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:21:34.615894+00:00
-- url     : https://prove2.me/submissions/f1b2ca4b-a47f-43c2-a64b-dfd893b84b3d

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Theorems.hex_59.hex_7d.Thm_CompanionTheory_D_gk_FinalFormK_etaleClosed_point_lifts_simple_roots_monic
import Theorems.hex_2e.hex_c9.Thm_CompanionTheory_D_gk_FinalFormK_integrable_gN
import Theorems.hex_53.hex_33.Thm_CompanionTheory_D_gk_FinalFormK_continuous_sig
import Theorems.hex_ff.hex_fd.Thm_CompanionTheory_D_gk_FinalFormK_continuous_cf
import Theorems.hex_75.hex_55.Thm_CompanionTheory_D_gk_FinalFormK_cf_bound
import Theorems.hex_01.hex_74.Thm_CompanionTheory_D_gk_FinalFormK_act_mul
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_f7.hex_ae.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_smul
import Theorems.hex_7f.hex_7d.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_sum
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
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
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
theorem _root_.solution [(haar : Measure (GM k r)).IsInvInvariant] {X : Obj k r} (hX : X.1.OK) {m : ℕ} (hD : Decay X.2 m)
    (hm : X.1.deg + (2 * r + k + 1) ^ 2 + 1 ≤ m) (T : URep k r) (c : X.1.ι) {w : X.2.R.H} (hw : w ∈ X.2.R.sm)
    (y : T.R.H) : (∀ x, Integrable (cf X c w x) haar) ∧ ∃ p, IsHom X (one T) p ∧ ∀ x y',
      ⟪y', (p x () : T.R.H)⟫_ℂ = ∫ g : GM k r, cf X c w x g * ⟪y', T.R.σ g.mat y⟫_ℂ ∂haar := by
  obtain ⟨C, Ws, hW, hb⟩ := cf_bound hX hD hm c hw
  have hI0 : ∀ x, Integrable (cf X c w x) haar := fun x =>
    (integrable_gN.const_mul _).mono' (continuous_cf hX c w x).aestronglyMeasurable (Eventually.of_forall (hb x))
  have hn : ∀ x (g : GM k r), ‖cf X c w x g • T.R.σ g.mat y‖ = ‖cf X c w x g‖ * ‖y‖ := fun x g => by
    rw [norm_smul, T.rep.2.1 _ g.mem]
  have hI : ∀ x, Integrable (fun g : GM k r => cf X c w x g • T.R.σ g.mat y) haar := fun x =>
    ((hI0 x).norm.mul_const ‖y‖).mono' ((continuous_cf hX c w x).smul (continuous_sig T y)).aestronglyMeasurable
      (Eventually.of_forall fun g => (hn x g).le)
  let f : M X →ₗ[ℂ] T.R.H :=
    { toFun := fun x => ∫ g : GM k r, cf X c w x g • T.R.σ g.mat y ∂haar
      map_add' := fun x x' => by
        rw [← integral_add (hI x) (hI x')]
        simp only [cf, map_add, Pi.add_apply, Submodule.coe_add, inner_add_right, add_smul]
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← integral_smul]
        simp only [cf, map_smul, Pi.smul_apply, Submodule.coe_smul, inner_smul_right, smul_smul] }
  obtain ⟨p, hp, hpf⟩ := etaleClosed_point_lifts_simple_roots_monic k r X T f hX
    ⟨C * ((∫ g : GM k r, B.gN g.mat ^ (-(((2 * r + k + 1) ^ 2 + 1 : ℕ) : ℝ)) ∂haar) * ‖y‖), Ws, hW, fun x => by
      refine (norm_integral_le_of_norm_le (((integrable_gN.const_mul
        (C * (Ws.map fun W => sn X W x).sum))).mul_const ‖y‖) (Eventually.of_forall fun g => ?_)).trans (le_of_eq ?_)
      · rw [hn]; exact mul_le_mul_of_nonneg_right (hb x g) (norm_nonneg _)
      · rw [integral_mul_const, integral_const_mul]; ring⟩
    (fun h hh x => by
      show ∫ g : GM k r, cf X c w (act X h x) g • T.R.σ g.mat y ∂haar = T.R.σ h (∫ g : GM k r, _ ∂haar)
      rw [← (T.R.σ h).integral_comp_comm (hI x),
        ← integral_mul_left_eq_self (fun g : GM k r => cf X c w (act X h x) g • T.R.σ g.mat y) (MG.mk _ h hh)]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only [map_smul, cf]
      rw [← act_mul hX (MG.mem _) hh, ← T.repOn.apply_mul hh g.mem]
      have : ((MG.mk (hGG k r) h hh * g)⁻¹).mat * h = (g⁻¹).mat := by
        show ((MG.mk (hGG k r) h hh * g)⁻¹ * MG.mk (hGG k r) h hh).mat = _
        rw [_root_.mul_inv_rev, inv_mul_cancel_right]
      rw [this]
      rfl)
  refine ⟨hI0, p, hp, fun x y' => ?_⟩
  rw [hpf]
  show ⟪y', ∫ g : GM k r, cf X c w x g • T.R.σ g.mat y ∂haar⟫_ℂ = _
  rw [← integral_inner (hI x)]
  simp only [inner_smul_right]
end CompanionTheory.D.gk.FinalFormK
