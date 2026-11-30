-- Prove2me | Theorems.hex_24.hex_0d.Thm_GlobalTheory_tensor_centralizer_flat
-- name    : GlobalTheory.tensor_centralizer_flat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:08:22.123694+00:00
-- url     : https://prove2.me/theorems/240d0190-dc93-50e9-9823-ec21403f1fc4
-- title:
--   Global Theory: tensor centralizer flat
-- statement:
--   The Global Theory construction uses the tensor centralizer flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorCentralizerInjectiveCommutantEq.lean#L6-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorCentralizerInjectiveCommutantEq.lean#L6-L51

import Mathlib
import Definitions.hex_4c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCentralizerInjectiveCommutantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory

theorem GlobalTheory.tensor_centralizer_flat : ∀ (K : Type) [Field K] [Algebra ℚ K] (C : Type) [Ring C] [Algebra ℚ C] (y : C),
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id K K) (Subalgebra.centralizer ℚ ({y} : Set C)).val) ∧
    ∀ w : K ⊗[ℚ] C, Commute w ((1 : K) ⊗ₜ[ℚ] y) → ∃ w' : K ⊗[ℚ] (Subalgebra.centralizer ℚ ({y} : Set C)),
      Algebra.TensorProduct.map (AlgHom.id K K) (Subalgebra.centralizer ℚ ({y} : Set C)).val w' = w := by sorry
