-- Prove2me | Theorems.hex_0e.hex_72.Thm_GlobalTheory_T_finrank_eq_zero_of_dual_killed_by_tensor
-- name    : GlobalTheory.T.finrank_eq_zero_of_dual_killed_by_tensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:23:54.386267+00:00
-- url     : https://prove2.me/theorems/0e72b094-5e43-42b8-8549-468608fdb1c4
-- title:
--   T: finrank eq zero of dual killed by tensor
-- statement:
--   The T construction uses the finrank eq zero of dual killed by tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqZeroOfDualKilledByTensorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqZeroOfDualKilledByTensorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_73.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqZeroOfDualKilledByTensor
import Mathlib
import Definitions.hex_da.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqZeroOfDualKilledByTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_eq_zero_of_dual_killed_by_tensor : ∀ (F : Type) [Field F] [NumberField F] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : 𝓞 F →+* Module.End ℤ X) (k : Type) [Field k] (ι : Type) [Fintype ι] (b : Module.Basis ι ℤ (𝓞 F)) (w : ι → k), w ≠ 0 → (∀ (l : X →+ k) (χ : X), ∑ i, w i * l (ρ (b i) χ) = 0) → Module.finrank ℤ X = 0 := by sorry
