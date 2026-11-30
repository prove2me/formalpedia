-- Prove2me | solution 1 for GlobalTheory.FlagHook.KapFormula.le_dimFl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:48.652561+00:00
-- url     : https://prove2.me/submissions/af43ec9e-27ed-48b7-9d4f-bd17eab3a770

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur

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
theorem _root_.solution {ι : Type} [Fintype ι] (τ : ι) (N k : ℕ) (hk : k ≤ N) : k ≤ dimFl ι N + 1 := by
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨τ⟩
  have h2 : N - 1 ≤ N * (N - 1) / 2 := by
    rcases Nat.lt_or_ge N 2 with h | h
    · omega
    · rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
      exact Nat.mul_le_mul_right _ h
  have h3 : N * (N - 1) / 2 ≤ dimFl ι N := Nat.le_mul_of_pos_left _ hc
  omega
end GlobalTheory.FlagHook.KapFormula
