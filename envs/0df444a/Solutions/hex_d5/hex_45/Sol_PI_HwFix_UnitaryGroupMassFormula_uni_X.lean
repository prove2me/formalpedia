-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.uni_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:22.837936+00:00
-- url     : https://prove2.me/submissions/9922a152-4ac8-4705-b478-a70745e79822

import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Definitions.hex_57.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_HwFixedExMain
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (g : ι → GL (Fin n) ℂ) (hg : MtwUni g) (v : ι × Fin n × Fin n) :
    trAct g (X v) - X v ∈ Ge (wt ι n) (wt ι n v + 1) := by
  obtain ⟨τ, a, c⟩ := v
  have hX : ∀ u : ι × Fin n × Fin n, wt ι n (τ, a, c) + 1 ≤ wt ι n u →
      (X u : MvPolynomial (ι × Fin n × Fin n) ℂ) ∈ Ge (wt ι n) (wt ι n (τ, a, c) + 1) := by
    intro u hu
    show ∀ m, Finsupp.weight (wt ι n) m < _ → coeff m (X u) = 0
    intro m hm
    classical
    rw [MvPolynomial.coeff_X', if_neg]
    rintro rfl
    simp [Finsupp.weight_apply, Finsupp.sum_single_index] at hm
    omega
  simp only [Formalism.L2.DIV.trAct, Formalism.GradedWeylDivisibility.blockAct, MvPolynomial.aeval_X]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  simp only [Matrix.transpose_apply, (hg τ).2 a, map_one, one_mul, add_sub_cancel_right]
  refine Submodule.sum_mem _ (fun b hb => ?_)
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  rcases lt_or_gt_of_ne hba with hlt | hgt
  · rw [MvPolynomial.C_mul']
    refine Submodule.smul_mem _ _ (hX _ ?_)
    simp only [wt]
    have := a.isLt
    have : (b : ℕ) < a := hlt
    omega
  · rw [(hg τ).1 b a hgt, map_zero, zero_mul]
    exact Submodule.zero_mem _
end PI.HwFix.UnitaryGroupMassFormula
