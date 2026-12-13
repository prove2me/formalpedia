-- Prove2me | Theorems.hex_37.hex_09.Thm_FeldmanNissan2026_lemma_3_2
-- name    : FeldmanNissan2026.lemma_3_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:46:43.792834+00:00
-- url     : https://prove2.me/theorems/37098c7d-5178-5843-8e80-41b099bffad4
-- title:
--   Lemma 3.2: no-regret
-- statement:
--   Let $v\ge0$, $n\ge2$, $0\le k<n$, and let $X_1,\dots,X_k$ be pairwise disjoint bundles none of which is $\gamma$-feasible for $n$ agents. Then every part of a leximin $(n-k)$-partition of the remaining goods is $\gamma$-feasible.
-- source:
--   M. Feldman and Y. Nissan, Pairwise Maximin Share and Its Epistemic Relaxation: Improved Approximations and Impossibilities, arXiv:2612.06515v1 (2026), Lemma 3.2

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FeldmanNissan2026

theorem lemma_3_2 {m n k : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (hn : 2 ≤ n) (hk : k < n)
    (X : Fin k → Finset (Fin m)) (hdisj : ∀ a b, a ≠ b → Disjoint (X a) (X b))
    (hX : ∀ a, ¬ IsFeasible v n γ (X a)) (Y : Fin m → Fin (n - k))
    (hY : IsLeximin v (Finset.univ \ Finset.univ.biUnion X) (n - k) Y) :
    ∀ i, IsFeasible v n γ (part (Finset.univ \ Finset.univ.biUnion X) Y i) := by sorry

end FeldmanNissan2026
