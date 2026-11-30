-- Prove2me | Theorems.hex_00.hex_6a.Thm_GlobalTheory_T_lattice_span_intersection_subspace
-- name    : GlobalTheory.T.lattice_span_intersection_subspace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:54:52.937615+00:00
-- url     : https://prove2.me/theorems/006aa16f-b0ab-5983-94e1-cee5a6415ba6
-- title:
--   T: lattice span intersection subspace
-- statement:
--   The T construction uses the lattice span intersection subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanIntersectionSubspaceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanIntersectionSubspaceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanIntersectionSubspace
import Mathlib
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanIntersectionSubspaceStatement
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

theorem GlobalTheory.T.lattice_span_intersection_subspace : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (E : Submodule (𝓞 K) (Fin r → K)) (V : Submodule K (Fin r → K)), Submodule.span K (E : Set (Fin r → K)) = ⊤ → Submodule.span K ((E ⊓ V.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin r → K)) : Set (Fin r → K)) = V := by sorry
