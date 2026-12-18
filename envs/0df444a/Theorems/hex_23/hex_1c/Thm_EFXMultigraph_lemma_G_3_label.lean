-- Prove2me | Theorems.hex_23.hex_1c.Thm_EFXMultigraph_lemma_G_3_label
-- name    : EFXMultigraph.lemma_G_3_label
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:28:31.961063+00:00
-- url     : https://prove2.me/theorems/231c626d-7f18-5fc8-962f-fa2df27d632d
-- title:
--   Lemma G.3 (label-faithful): update rule F1
-- statement:
--   This is the label-faithful form of **Lemma G.3** (update rule (F1)), together with the facts needed to run (F1) as an algorithm.
--
--   Let $X$ be a height-one allocation and let $i,j,k$ be agents satisfying the preconditions of update rule (F1) (Definition G.2):
--
--   1. $j\to i$;
--   2. $k$ is non-resented and does not possess $a_{k,j}$;
--   3. $a_{j,k}\cup D_k(X)\succ_k X_k$;
--   4. only $k$ may hold more than one unit bundle;
--   5. $i$ is a most-resented agent of $j$.
--
--   Assume moreover that for every resent edge $p\to q$ with $p\neq k$ and $q$ most-resented by $p$,
--   $$a_{p,q}\succeq_p A_p(X)\cup X_p .$$
--
--   Let $\hat X$ be the allocation of (F1) before Reduce Trees: $\hat X_k=a_{k,j}\cup(B_k\setminus E_{k,j})$, $\hat X_j=a_{j,i}$, $\hat X_i=\mathrm{choose}(i)$, and every other agent $r$ with $X_r\subseteq E_{r,k}$ receives $a_{r,k}$. Then:
--
--   1. every partial execution of $\mathrm{Reduce\ Trees}(\hat X,i)$ has at most $n$ iterations;
--   2. Reduce Trees can never get stuck: whenever the current tree has height more than one, BreakTree can be executed;
--   3. every output $X'$ satisfies the following:
--      - $k,j,i$ are distinct;
--      - FP1 and FP2 hold;
--      - $$X'_k=a_{k,j}\cup(B_k\setminus E_{k,j}),$$ so $k$ holds $b_{p,k}$ from $E_{k,p}$ for every $p\notin\{j,k\}$;
--      - $v_k(X'_k)>v_k(X_k)$;
--      - FP4 and FP5 hold with respect to $(k,u=j,v=i)$.
--
--   The exact form of $X'_k$ replaces FP3 of the paper. FP3 says that $k$ does not possess $a_{k,p}$ for $p\neq u$, but in the formalization possession is set equality, and $b_{p,k}$ may equal $a_{k,p}$ as a set. The milestone `lemma_G_3` is false for this reason (see its disproof). The strict increase of $v_k(X_k)$ is the termination measure of the (F1) loop in Lemma G.6.
-- source:
--   Afshinmehr et al., EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, p. 60, Definition G.2 and Lemma G.3 (with Lemmas 4.3, 4.6)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma G.3 (arXiv:2606.18665v1, p. 60), label-faithful form, together with the facts needed to
run update (F1). Let `X` satisfy the preconditions of (F1) for `(i, j, k)` and assume that for every
resent edge `p → q` with `p ≠ k` and `q` most-resented by `p`, `a_{p,q} ⪰_p A_p(X) ∪ X_p`. Let `B` be
a value of `choose(i)`. Then `Reduce Trees(X̂, i)` terminates within `n` iterations and cannot get
stuck, and every result `X'` satisfies: `k, j, i` are distinct, FP1, FP2,
`X'_k = a_{k,j} ∪ (B_k \ E_{k,j})` (so `k` holds `b_{p,k}` from `E_{k,p}` for every `p ∉ {j, k}`,
the label-faithful form of FP3), `v_k(X_k) < v_k(X'_k)`, FP4 and FP5 with respect to
`(k, u = j, v = i)`. -/
theorem lemma_G_3_label {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable)
    (U : UnitBundles I) (X : Alloc n m) (i j k : Fin n) (hpre : F1Pre U X i j k)
    (hprop : ∀ p q, Resents U X p q → p ≠ k → MostResents U X p q →
      I.v p (Aset U X p ∪ X p) ≤ I.v p (U.a p q))
    (B : Finset (Fin m)) (hB : IsChoose U (f1Assign U X i j k) i B) :
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (f1Assign U X i j k) i B) i len Xs roots →
      len ≤ n) ∧
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (f1Assign U X i j k) i B) i len Xs roots →
      TreeHeightGtOne U (Xs len) (roots len) → ∃ X' j', BreakTreeStep U (Xs len) (roots len) X' j') ∧
    ∀ X' len, ReduceTreesRun U (Function.update (f1Assign U X i j k) i B) i X' len →
      [k, j, i].Nodup ∧ FP1 U X' ∧ FP2 U X' k ∧
      X' k = U.a k j ∪ (Bset U k \ I.graph.Eij k j) ∧ I.v k (X k) < I.v k (X' k) ∧
      FP4 U X' j i ∧ FP5 U X' k j i := by sorry

end EFXMultigraph
