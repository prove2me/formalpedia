-- Prove2me | Theorems.hex_21.hex_d4.Thm_GlobalTheory_TensorDecomp_cyc_apply_le
-- name    : GlobalTheory.TensorDecomp.cyc_apply_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:15:59.472145+00:00
-- url     : https://prove2.me/theorems/21d4e268-3a4c-5c7c-b8a2-b5181e4403da
-- title:
--   Tensor Decomp: cyc apply le
-- statement:
--   The Tensor Decomp construction uses the cyc apply le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L86-L92

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
variable {ι : Type} {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  (a : ∀ i, G i → Module.End ℂ W)
variable {a}

theorem GlobalTheory.TensorDecomp.cyc_apply_le (hc : ∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g) {i j : ι} (hij : i ≠ j)
    {α : Module.End ℂ W} (hα : α ∈ alg a i) (w : W) : cyc a j (α w) ≤ (cyc a j w).map α := by sorry
