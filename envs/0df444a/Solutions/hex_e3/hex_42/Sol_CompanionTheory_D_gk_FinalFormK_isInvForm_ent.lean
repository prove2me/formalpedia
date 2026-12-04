-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.isInvForm_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:19:31.728861+00:00
-- url     : https://prove2.me/submissions/b41743b1-8ab7-4aa4-a28b-977c230f9944

import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_fe.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_LieAlgebraHomomorphism
import Theorems.hex_50.hex_d2.Thm_CompanionTheory_D_gk_FinalFormK_ent_lin
import Theorems.hex_f2.hex_81.Thm_CompanionTheory_D_gk_FinalFormK_ent_bdd
import Theorems.hex_8a.hex_f9.Thm_CompanionTheory_D_gk_FinalFormK_act_one_coe
import Theorems.hex_89.hex_ca.Thm_CompanionTheory_D_gk_FinalFormK_ent_one
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_fe.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x6_ent
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_63.hex_22.Thm_P2M_CompanionTheory_D_Upq_Sm_dsigW_eq__320e841fce93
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
open Matrix Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution {T T' : URep k r} {f : M (one T) →ₗ[ℂ] M (one T')} (hf : IsHom (one T) (one T') f) :
    IsInvForm T.R T'.R fun x y => ⟪y, ent f () () x⟫_ℂ := by
  have hl := ent_lin f () ()
  obtain ⟨C, Ws, hW, hb⟩ := ent_bdd hf () ()
  refine ⟨fun x hx x' hx' y _ => by beta_reduce; rw [hl.1 x x' hx hx', inner_add_right],
    fun a x hx y _ => by beta_reduce; rw [hl.2 a x hx, inner_smul_right], fun x _ y _ y' _ => inner_add_left _ _ _,
    fun a x _ y _ => inner_smul_left _ _ _, fun g hg x hx y _ => ?_, C, Ws, [[]], fun W hW0 => ?_,
    fun x hx y _ => ?_⟩
  · have : ent f () () (T.R.σ g x) = T'.R.σ g (ent f () () x) := by
      let z : M (one T) := fun _ => ⟨x, hx⟩
      have h1 := ent_one f (act (one T) g z) ()
      rw [act_one_coe T hg, ← LinearMap.comp_apply, hf.equiv g hg, LinearMap.comp_apply, act_one_coe T' hg,
        ent_one] at h1
      exact h1.symm
    beta_reduce
    rw [this]
    exact (⟨(T'.R.σ g : T'.R.H →ₗ[ℂ] T'.R.H), T'.rep.2.1 g hg⟩ : T'.R.H →ₗᵢ[ℂ] T'.R.H).inner_map_map _ _
  · rcases List.mem_append.1 hW0 with h | h
    · exact hW W h
    · rw [List.mem_singleton.1 h]; simp
  · simp only [dsigW_eq', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
end CompanionTheory.D.gk.FinalFormK
