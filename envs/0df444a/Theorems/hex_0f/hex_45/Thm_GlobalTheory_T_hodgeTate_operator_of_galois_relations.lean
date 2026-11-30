-- Prove2me | Theorems.hex_0f.hex_45.Thm_GlobalTheory_T_hodgeTate_operator_of_galois_relations
-- name    : GlobalTheory.T.hodgeTate_operator_of_galois_relations
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:27:03.898365+00:00
-- url     : https://prove2.me/theorems/0f45edf1-9435-40ea-a619-d087bd63cdbb
-- title:
--   T: hodge Tate operator of galois relations
-- statement:
--   The T construction uses the hodge Tate operator of galois relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateOperatorOfGaloisRelationsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateOperatorOfGaloisRelationsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_55.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateOperatorOfGaloisRelations
import Mathlib
import Definitions.hex_f9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateOperatorOfGaloisRelationsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodgeTate_operator_of_galois_relations : ∀ {k : Type} [Field k] (d N q : ℕ) (p : Fin d → ℕ) (a b z w : k) (y y' v v₀ e r sy sv : Matrix (Fin d) (Fin d) k), a ≠ 0 → b ≠ 0 → z * w = 1 → y * y' = a ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) k) → y * v₀ = a ^ N • v → a ^ N • (r * sy) = b ^ N • (y * e) → r * sv * Matrix.diagonal (fun j => w ^ p j) = w ^ q • v → sy * v₀ = b ^ N • sv → ∃ u : Matrix (Fin d) (Fin d) k, u * y = y * e ∧ u * v = v * Matrix.diagonal (fun i => z ^ ((p i : ℤ) - q)) := by sorry
