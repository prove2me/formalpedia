-- Prove2me | Theorems.hex_26.hex_b3.Thm_FeldmanNissan2026_lemma_2_10
-- name    : FeldmanNissan2026.lemma_2_10
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:46:04.014675+00:00
-- url     : https://prove2.me/theorems/26b32d7c-37f3-5f69-8820-9f069aa13c56
-- title:
--   Lemma 2.10: matching whose neighbourhood is closed
-- statement:
--   In a bipartite graph with sides of equal size $r$ in which some left vertex is adjacent to every right vertex, there is a nonempty matching $\{(a_1,b_1),\dots,(a_k,b_k)\}$ with $N(\{b_1,\dots,b_k\})=\{a_1,\dots,a_k\}$.
-- source:
--   M. Feldman and Y. Nissan, Pairwise Maximin Share and Its Epistemic Relaxation: Improved Approximations and Impossibilities, arXiv:2612.06515v1 (2026), Lemma 2.10 (Lemma 3.3 of Akrami and Rathi)

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FeldmanNissan2026

theorem lemma_2_10 (r : ℕ) (adj : Fin r → Fin r → Prop) (h : ∃ a, ∀ b, adj a b) :
    ∃ Bm : Finset (Fin r), Bm.Nonempty ∧ ∃ f : Fin r → Fin r, Set.InjOn f Bm ∧
      (∀ b ∈ Bm, adj (f b) b) ∧ ∀ a, (∃ b ∈ Bm, adj a b) ↔ a ∈ Bm.image f := by sorry

end FeldmanNissan2026
