-- Prove2me | solution 1 for CompanionTheory.D.gk.Poul.exists_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:54:42.056604+00:00
-- url     : https://prove2.me/submissions/fcf7c17e-3b48-40e0-973b-c89c55096873

import Definitions.hex_02.hex_71.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_ExistsIsBump
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Definitions.hex_b0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Unimod
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_7d.hex_13.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeries__Poulsen_b54a5a55a6942064
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Theorems.hex_b7.hex_41.Thm_CompanionTheory_D_gk_Poul_isInvInvariant_haar
import Theorems.hex_f0.hex_0d.Thm_CompanionTheory_D_gk_Poul_theta_eq
import Theorems.hex_af.hex_00.Thm_CompanionTheory_D_gk_Poul_sum_get
import Theorems.hex_a3.hex_7a.Thm_CompanionTheory_D_Upq_Sm_ex_mem_of_lie
import Theorems.hex_34.hex_4a.Thm_CompanionTheory_D_gk_Poul_IsInv_exists_op
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_ea.Thm_CompanionTheory_LimBd_SchurHpk_isIrredOn_of_ds
import Theorems.hex_a0.hex_5b.Thm_CompanionTheory_LimBd_SchurHpk_isURepOn_of_ds
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_63.hex_22.Thm_P2M_CompanionTheory_D_Upq_Sm_dsigW_eq__320e841fce93
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group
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



set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.Poul
open PI PI.UpqRep CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.admitted CompanionTheory.LimBd
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.Poul
theorem _root_.solution {ε ε' : Fin (2 * r + k + 1) → Bool} {mu mu' : Fin (2 * r + k + 1) → ℝ} {R R' : BranchingSupport.Rep k r}
    (hR : R.IsDS ε mu) (hR' : R'.IsDS ε' mu') {B : R.H → R'.H → ℂ} (hB : BranchingSupport.IsInvForm R R' B) :
    ∃ T : R'.H →L[ℂ] R.H, (∀ g ∈ UH (Hpk k r), ∀ y, T (R'.σ g y) = R.σ g (T y)) ∧
      ∀ x ∈ R.sm, ∀ y ∈ R'.sm, B x y = ⟪T y, x⟫_ℂ := by
  have hG : IsMatGroup (UH (Hpk k r)) := PI.QuotSetU.UnitaryGroupMassFormula.unitary_hermitian_group k r
  have hU := SchurHpk.isURepOn_of_ds hR.2
  have hU' := SchurHpk.isURepOn_of_ds hR'.2
  obtain ⟨h1, h2, h3, h4, h5, C, Ws, Ws', hW, hbd⟩ := hB
  obtain ⟨P, hP, hDS⟩ := id hR.2
  obtain ⟨P', -, hDS'⟩ := id hR'.2
  have := hDS.2.1
  have := hDS'.2.1
  have := isInvInvariant_haar hP.1 hG
  have hI : IsInv (UH (Hpk k r)) R.σ R'.σ Ws.get Ws'.get C B :=
    { add_left := fun x x' y hx hx' hy => h1 x hx x' hx' y hy
      smul_left := fun a x y hx hy => h2 a x hx y hy
      add_right := fun x y y' hx hy hy' => h3 x hx y hy y' hy'
      smul_right := fun a x y hx hy => h4 a x hx y hy
      inv := fun g hg x y hx hy => h5 g hg x hx y hy
      bd := fun x y hx hy => by
        rw [sum_get Ws fun W => ‖dsW R.σ W x‖, sum_get Ws' fun W => ‖dsW R'.σ W y‖]
        simpa only [dsigW_eq'] using hbd x hx y hy }
  obtain ⟨T, hT, hTB⟩ := hI.exists_op (hG := hG) (theta k r) theta_eq ⟨hG.2.1, hG.2.2.1, hU.1.1, hU.1.2⟩
    ⟨hG.2.1, hG.2.2.1, hU'.1.1, hU'.1.2⟩ hU.2.1 hU'.2.1 hU.2.2 hU'.2.2 (SchurHpk.isIrredOn_of_ds hR.2)
    (SchurHpk.isIrredOn_of_ds hR'.2)
    (fun i X hX t => ex_mem_of_lie (hW _ (List.mem_append_left _ (List.get_mem _ _)) X hX) t)
    (fun i X hX t => ex_mem_of_lie (hW _ (List.mem_append_right _ (List.get_mem _ _)) X hX) t)
  exact ⟨T, hT, fun x hx y hy => hTB x y hx hy⟩
end CompanionTheory.D.gk.Poul
