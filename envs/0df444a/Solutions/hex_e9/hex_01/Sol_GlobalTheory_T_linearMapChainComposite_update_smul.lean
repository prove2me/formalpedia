-- Prove2me | solution 1 for GlobalTheory.T.linearMapChainComposite_update_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:31:50.706335+00:00
-- url     : https://prove2.me/submissions/223e59ca-33dd-49f1-9547-5e944fad8db3

import Mathlib
import Definitions.hex_4a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateSmul
import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_3e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateSmulStatement
import Theorems.hex_f3.hex_8d.Thm_GlobalTheory_ChainSmul_chainTo_update_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FunObj
set_option maxHeartbeats 1000000
theorem solution : ∀ {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) (j₀ : ℕ)
    (c : ℂ) (A : V j₀ →ₗ[ℂ] V (j₀ + 1)) (n : ℕ), j₀ < n →
    chainTo (Function.update k j₀ (c • A)) n = c • chainTo (Function.update k j₀ A) n := by
  first | exact @GlobalTheory.ChainSmul.chainTo_update_smul | exact GlobalTheory.ChainSmul.chainTo_update_smul | (intros; apply GlobalTheory.ChainSmul.chainTo_update_smul <;> assumption)
