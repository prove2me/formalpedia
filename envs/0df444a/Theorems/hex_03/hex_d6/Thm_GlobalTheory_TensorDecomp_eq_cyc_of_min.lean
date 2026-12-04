-- Prove2me | Theorems.hex_03.hex_d6.Thm_GlobalTheory_TensorDecomp_eq_cyc_of_min
-- name    : GlobalTheory.TensorDecomp.eq_cyc_of_min
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:16:53.196935+00:00
-- url     : https://prove2.me/theorems/03d65cc9-17bc-5ae5-9010-ec7209bf276c
-- title:
--   Tensor Decomp: eq cyc of min
-- statement:
--   The Tensor Decomp construction uses the eq cyc of min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L94-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L94-L112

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

theorem GlobalTheory.TensorDecomp.eq_cyc_of_min [Fintype ι] [FiniteDimensional ℂ W]
    (hc : ∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g) {w₀ : W}
    (hmin : ∀ w : W, w ≠ 0 → ∑ i, finrank ℂ (cyc a i w₀) ≤ ∑ i, finrank ℂ (cyc a i w))
    (i : ι) (N : Submodule ℂ W) (hle : N ≤ cyc a i w₀) (hN : ∀ g, ∀ x ∈ N, a i g x ∈ N) (hne : N ≠ ⊥) :
    N = cyc a i w₀ := by sorry
