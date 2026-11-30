-- Prove2me | solution 1 for GlobalTheory.T.symEdge_stable_submodule_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:08:56.401223+00:00
-- url     : https://prove2.me/submissions/8dee275a-bb9b-4347-ae57-e254fc5367f6

import Mathlib
import Definitions.hex_15.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymEdgeStableSubmoduleEqTop
import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymEdgeStableSubmoduleEqTopStatement
import Theorems.hex_8d.hex_17.Thm_GlobalTheory_symEdge_span_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (n ρ κ : ℕ), n = 2 * ρ + κ + 1 → 1 ≤ ρ → ∀ (a : Fin n → Fin n → k), (∀ i j, symEdge ρ κ i j → a i j ≠ 0) → ∀ (V : Submodule k (Fin n → k)), V ≠ ⊥ → (∀ w ∈ V, (fun j => ∑ i, if symEdge ρ κ i j then a i j * w i else 0) ∈ V) → (∀ i j : Fin n, i < j → ¬(ρ ≤ i.val ∧ i.val < ρ + κ ∧ j.val = ρ + κ) → ∀ w ∈ V, Pi.single i (w j) ∈ V) → V = ⊤ := by
  first | exact @GlobalTheory.symEdge_span_eq_top | exact GlobalTheory.symEdge_span_eq_top | (intros; apply GlobalTheory.symEdge_span_eq_top <;> assumption)
end _root_.GlobalTheory.T
