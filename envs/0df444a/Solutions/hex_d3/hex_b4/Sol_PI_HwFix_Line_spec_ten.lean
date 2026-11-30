-- Prove2me | solution 1 for PI.HwFix.Line.spec_ten
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:17:48.466051+00:00
-- url     : https://prove2.me/submissions/41164906-2d72-4fb2-a16e-681755c427b8

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
import Theorems.hex_18.hex_0c.Thm_PI_HwFix_Line_spec_blockEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace PI.HwFix.Line
theorem _root_.solution (τ : ι) (y : ι × Fin n × Fin n → ℂ) (f : ι → MvPolynomial (Fin n × Fin n) ℂ) :
    ∃ c : ℂ, spec τ y (ten f) = c • f τ := by
  refine ⟨∏ σ ∈ Finset.univ.erase τ, eval (fun w => y (σ, w)) (f σ), ?_⟩
  unfold ten
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ), spec_blockEmb, if_pos rfl]
  have : ∏ σ ∈ Finset.univ.erase τ, spec τ y (Formalism.GradedWeylDivisibility.blockEmb ℂ σ (f σ)) =
      C (∏ σ ∈ Finset.univ.erase τ, eval (fun w => y (σ, w)) (f σ)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun σ hσ => ?_
    rw [spec_blockEmb, if_neg (Finset.ne_of_mem_erase hσ)]
  rw [this, MvPolynomial.smul_eq_C_mul, mul_comm]
end PI.HwFix.Line
