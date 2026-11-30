-- Prove2me | Theorems.hex_34.hex_ea.Thm_FD1D_completeHaar_crossTerm_symmetry_of_invariant_swaps
-- name    : FD1D.completeHaar_crossTerm_symmetry_of_invariant_swaps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:09:22.520179+00:00
-- url     : https://prove2.me/theorems/34eafd1b-beff-4b6f-b671-ca92e4bc4cfa
-- title:
--   FD1 D: complete Haar cross Term symmetry of invariant swaps
-- statement:
--   Abstract complete-tree cancellation criterion.  A swap at a node negates
--   that node's coefficient and fixes every strictly shallower coefficient.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L94-L122
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L94-L122

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.completeHaar_crossTerm_symmetry_of_invariant_swaps
    {L : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (b : Ω → CompleteHaarNode L → ℝ)
    (swap : ∀ d : Fin L, DyadicNode d.val → Equiv.Perm Ω)
    (hinv : ∀ d v, FiniteKernel.LawInvariant μ (swap d v))
    (hflip : ∀ d v ω, b (swap d v ω) ⟨d, v⟩ = -b ω ⟨d, v⟩)
    (hshallower : ∀ d v k w, k.val < d.val →
      ∀ ω, b (swap d v ω) ⟨k, w⟩ = b ω ⟨k, w⟩) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun ω => b ω i * b ω j) := by sorry
