-- Prove2me | Theorems.hex_16.hex_5b.Thm_EFXMultigraph_lemma_4_2
-- name    : EFXMultigraph.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:04.028121+00:00
-- url     : https://prove2.me/theorems/165b8cb7-0106-5f1e-a2eb-8e1a6479827a
-- title:
--   Lemma 4.2 — BreakTree keeps a unitary orientation and a forest and clears resentment along the critical path
-- statement:
--   Lemma 4.2 (arXiv:2606.18665v1, p. 12). Let $X$ be basic, $T$ a resent tree with root $r$ and $H(T)\ge2$, and $i_1\to\dots\to i_k$ its critical path. After BreakTree$(X,T)$: (1) the allocation is a unitary orientation; (2) $i_2,\dots,i_{k-1}$ resent nobody; (3) $i_1,\dots,i_{k-2},i_k$ are non-resented; (4) every $t\ne i_k$ that did not resent $u$ still does not resent $u$; (5) the resent graph is a forest.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Lemma 4.2, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 4.2 (arXiv:2606.18665v1, p. 12). Let `X` be basic, `T` the resent tree with root `r` and
`H(T) ≥ 2`, and `i_1 → ⋯ → i_k` its critical path (`i_ℓ = p (ℓ-1)`). After `BreakTree(X, T)`
(returning `X'`):
1. the allocation remains a unitary orientation;
2. agents `i_2, …, i_{k-1}` do not resent any agent;
3. agents `i_1, …, i_{k-2}, i_k` are non-resented;
4. for every `t ≠ i_k`, if `t` did not resent `u`, then `t` does not resent `u` in `X'`;
5. the resent graph remains a forest. -/
theorem lemma_4_2 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsBasic U X) (r : Fin n) (hr : ¬ IsResented U X r)
    (hH : TreeHeightGtOne U X r) (k : ℕ) (p : ℕ → Fin n) (hp : IsCriticalPath U X r k p)
    (B : Finset (Fin m)) (hB : IsChoose U (breakTreeAssign U X k p) (p (k - 1)) B)
    (X' : Alloc n m) (hX' : X' = Function.update (breakTreeAssign U X k p) (p (k - 1)) B) :
    (IsOrientation I.graph X' ∧ IsUnitary U X') ∧
    (∀ t, 1 ≤ t → t ≤ k - 2 → ∀ y, ¬ Resents U X' (p t) y) ∧
    (∀ t, (t ≤ k - 3 ∨ t = k - 1) → ¬ IsResented U X' (p t)) ∧
    (∀ x, x ≠ p (k - 1) → ∀ y, ¬ Resents U X x y → ¬ Resents U X' x y) ∧
    ResentForest U X' := by sorry

end EFXMultigraph
