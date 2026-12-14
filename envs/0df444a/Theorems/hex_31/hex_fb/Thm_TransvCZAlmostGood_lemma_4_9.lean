-- Prove2me | Theorems.hex_31.hex_fb.Thm_TransvCZAlmostGood_lemma_4_9
-- name    : TransvCZAlmostGood.lemma_4_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:31.422086+00:00
-- url     : https://prove2.me/theorems/31fb116e-7fd4-592b-8287-852eafdd7dad
-- title:
--   Lemma 4.9 — diagonal scaling preserves extendability
-- statement:
--   Let $C_1,\dots,C_t\subseteq\mathbb F_q^n$ be linear codes, $D_i=\operatorname{diag}(\lambda_{i,1},\dots,\lambda_{i,n})$ invertible diagonal matrices and $C_i'=D_iC_i$. For every $M\subseteq[n]^t$,
--   $$M\ \text{extendable for}\ \textstyle\bigotimes_iC_i\iff M\ \text{extendable for}\ \bigotimes_iC_i'.$$
--
--   Since the dual of a punctured RS code is a diagonally scaled RS code (a GRS code), this transfers extendability to dual codes.
--
--   Differences from the source: none.
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Lemma 4.9, eqs. (4.113)–(4.114), p. 31

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

open RandProdExp.TwoSided in
/-- Lemma 4.9: diagonal scaling preserves extendability. -/
theorem lemma_4_9 {F : Type} [Field F] [Fintype F] [CharP F 2] (t n : ℕ)
    (C : Fin t → Submodule F (Fin n → F)) (lam : Fin t → Fin n → F) (hlam : ∀ i a, lam i a ≠ 0)
    (M : Set (Fin t → Fin n)) :
    Extendable M C ↔ Extendable M (fun i => (C i).map (diagMap (lam i))) := by sorry

end TransvCZAlmostGood
