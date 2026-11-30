-- Prove2me | solution 1 for GlobalTheory.FlagHook.KapFormula.hookFl_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:04.580902+00:00
-- url     : https://prove2.me/submissions/969282d5-d07e-44be-a83a-5cdc3f24c42a

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur
import Theorems.hex_d8.hex_25.Thm_GlobalTheory_FlagHook_KapFormula_altCoeff_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula
namespace GlobalTheory.FlagHook.KapFormula
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (τ : ι) (k : ℕ)
    {α : Type} (s : Finset α) (P : α → MvPolynomial (ι × Fin N) ℝ) :
    hookFl τ k (∑ a ∈ s, P a) = ∑ a ∈ s, hookFl τ k (P a) := by
  simp only [hookFl, altCoeff_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
end GlobalTheory.FlagHook.KapFormula
