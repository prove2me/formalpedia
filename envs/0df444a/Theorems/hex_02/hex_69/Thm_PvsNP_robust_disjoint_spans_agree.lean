-- Prove2me | Theorems.hex_02.hex_69.Thm_PvsNP_robust_disjoint_spans_agree
-- name    : PvsNP.robust_disjoint_spans_agree
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:35:31.433467+00:00
-- url     : https://prove2.me/theorems/02696f47-654a-4409-b703-5193d9700717
-- title:
--   Disjoint spanning sets force agreement under bounded measurement errors
-- statement:
--   Suppose a target vector lies in the span of each of more than twice t pairwise disjoint sets of retained rows. Two linear predictors that each disagree with the observed values on at most t retained rows give the same value at the target.
-- source:
--   Prefix-local prediction in the one-work-tape decoder for sparse errors around affine probe families.

import Mathlib

theorem PvsNP.robust_disjoint_spans_agree {F V I Layer : Type*} [Field F] [AddCommGroup V]
    [Module F V] [DecidableEq I] [DecidableEq F] [Fintype Layer]
    (retained : Finset I) (layers : Layer → Finset I) (row : I → V) (target : V)
    (observed : I → F) (left right : V →ₗ[F] F) (t : ℕ)
    (inRetained : ∀ layer, layers layer ⊆ retained)
    (disjoint : Pairwise fun a b => Disjoint (layers a) (layers b))
    (spans : ∀ layer, target ∈ Submodule.span F (row '' (layers layer : Set I)))
    (leftFits : (retained.filter (fun i => left (row i) ≠ observed i)).card ≤ t)
    (rightFits : (retained.filter (fun i => right (row i) ≠ observed i)).card ≤ t)
    (many : 2 * t < Fintype.card Layer) :
    left target = right target := by sorry
