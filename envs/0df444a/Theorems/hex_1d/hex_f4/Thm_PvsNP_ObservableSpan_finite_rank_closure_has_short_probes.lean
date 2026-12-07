-- Prove2me | Theorems.hex_1d.hex_f4.Thm_PvsNP_ObservableSpan_finite_rank_closure_has_short_probes
-- name    : PvsNP.ObservableSpan.finite_rank_closure_has_short_probes
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T13:59:54.380325+00:00
-- url     : https://prove2.me/theorems/1df4000c-9739-5766-b16c-ef332aaa8e8e
-- title:
--   Finite-rank observation closure is spanned by short probes
-- statement:
--   Consider a set of initial linear observations in a vector space and a family of linear operators on that space. Let the observation closure span all images of the initial observations under all finite operator words. Assume this closure has finite dimension r, even if the ambient vector space can be infinite-dimensional. Prove that words of length at most r already span the closure.
-- source:
--   Finite-rank realization and reachability span for weighted automata, applied to symbolic observations of deterministic updates.

import Mathlib

set_option autoImplicit false

theorem PvsNP.ObservableSpan.finite_rank_closure_has_short_probes {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (op : A → V →ₗ[K] V) (initial : Set V)
    [finite : Module.Finite K (Submodule.span K {v | ∃ word : List A, ∃ z ∈ initial,
      word.foldr (fun a p => op a p) z = v})] :
    Submodule.span K {v | ∃ word : List A,
      word.length ≤ Module.finrank K (Submodule.span K {u | ∃ w : List A, ∃ z ∈ initial,
        w.foldr (fun a p => op a p) z = u}) ∧
      ∃ z ∈ initial, word.foldr (fun a p => op a p) z = v} =
    Submodule.span K {v | ∃ word : List A, ∃ z ∈ initial,
      word.foldr (fun a p => op a p) z = v} := by
  sorry
