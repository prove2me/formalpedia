-- Prove2me | Theorems.hex_1e.hex_db.Thm_HKOT23_FiniteSampler_embedded_tensor_op_norm
-- name    : HKOT23.FiniteSampler.embedded_tensor_op_norm
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:29:26.944192+00:00
-- url     : https://prove2.me/theorems/1edba140-4082-5974-8e03-6dcf588e5e71
-- title:
--   Operator norm under spectator extension and reindexing
-- statement:
--   Tensor a finite matrix with the identity on the spectator space, and relabel the product basis by any equivalence. The Euclidean operator norm of the result is bounded by the original operator norm.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Kronecker

theorem HKOT23.FiniteSampler.embedded_tensor_op_norm {I J X : Type*}
    [Fintype I] [Fintype J] [Fintype X] [DecidableEq I] [DecidableEq J] [DecidableEq X]
    (e : I × J ≃ X) (A : Matrix I I ℂ) :
    ‖Matrix.reindex e e (A ⊗ₖ (1 : Matrix J J ℂ))‖ ≤ ‖A‖ := by sorry
