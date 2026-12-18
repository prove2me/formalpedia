-- Prove2me | Theorems.hex_48.hex_42.Thm_UnionShapley_lemma_22
-- name    : UnionShapley.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:29.445169+00:00
-- url     : https://prove2.me/theorems/4842ca92-4258-5c40-afb8-4268aacc171f
-- title:
--   Lemma 22 — merge-weight subset sum
-- statement:
--   For $Q,S\subseteq N$, the merge-weight sum over $Q\setminus S\subseteq T\subseteq N\setminus S$ equals $1/(|Q|-|S\cap Q|+1)$.
--
--   Differences from the source: none.
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Lemma 22, p. 20 (PDF 20)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

universe u

/-- Kępczyński–Skibski, Lemma 22. -/
theorem lemma_22 {α : Type u} [Fintype α] [DecidableEq α]
    (N Q S : Finset α) (hQN : Q ⊆ N) (hSN : S ⊆ N) :
    (∑ T ∈ (N \ S).powerset.filter (fun T => Q \ S ⊆ T),
      mergeWeight N.card S.card T.card) =
      1 / ((Q.card - (S ∩ Q).card + 1 : ℕ) : ℝ) := by sorry

end UnionShapley
