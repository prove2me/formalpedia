-- Prove2me | Theorems.hex_3e.hex_4c.Thm_EFXMultigraph_lemma_G_3_v2
-- name    : EFXMultigraph.lemma_G_3_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T16:51:16.150393+00:00
-- url     : https://prove2.me/theorems/3e4cefda-cf29-5f15-a515-3b8756027f92
-- title:
--   Lemma G.3 — update F1 produces an allocation with FP1, FP2, FP3′, FP4, FP5 for (k, u = j, v = i)
-- statement:
--   Lemma G.3 (arXiv:2606.18665v1, p. 60). If (F1) is executed on a height-one $X$ in which $k$ is non-resented and only $k$ may hold more than one unit bundle, and $a_{p,q}\succeq_pA_p(X)\cup X_p$ for every $p\to q$ with $p\ne k$ and $q$ a most-resented agent of $p$, then the result $X'$ satisfies FP1, FP2, FP3′, FP4 and FP5 with respect to $(k,u=j,v=i)$, where FP3′ is: for every agent $p\notin\{u,k\}$, $X'_k\cap E_{k,p}=b_{p,k}$.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
--   - reading: agent k possesses (has / holds) a_{k,j} → Possesses: a_{k,j} ≠ ∅ and X_k ∩ E_{k,j} = a_{k,j}; reason: an empty unit bundle (e.g. a_{k,j} = ∅ for non-adjacent k, j) is not something an agent holds; otherwise 'k possesses a_{k,j}' would hold for every non-neighbour j
--   - reading: update F1 on agents i, j, k → F1Pre requires k ≠ j; reason: F1 assigns different bundles to k and j (Def. G.2); k ≠ i follows from k non-resented
--   - correction: FP3: for any $p\ne u$, $k$ does not possess the unit bundle $a_{k,p}$ → FP3′: for every $p\notin\{u,k\}$, $X'_k\cap E_{k,p}=b_{p,k}$; reason: the paper's FP3 is about labelled unit bundles, and (F1) gives $k$ the bundle $b_{p,k}$ from every $E_{k,p}$ with $p\notin\{u,k\}$; the superseded formalization compared sets of goods ($X'_k\cap E_{k,p}\ne a_{k,p}$), which fails whenever $a_{k,p}$ and $b_{p,k}$ are the same set; FP3′ implies that $k$ possesses $a_{k,p}$ as a set only if $a_{k,p}=b_{p,k}$
--
--   **Formalization Note.** This statement supersedes `EFXMultigraph.lemma_G_3`, which is false as formalized. Hypotheses, FP1, FP2, FP4 and FP5 are unchanged; only the third conjunct of the conclusion is replaced by FP3′, written with the predicate `Holds`.
-- source:
--   arXiv:2606.18665v1, Lemma G.3, p. 60 (PDF 60)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma G.3 (arXiv:2606.18665v1, p. 60). If update (F1) is executed on a height-one allocation `X`
in which `k` is non-resented and only `k` may hold more than one unit bundle, and for every resent
edge `p → q` with `p ≠ k` and `q` a most-resented agent of `p`, `a_{p,q} ⪰_p A_p(X) ∪ X_p`, then the
resulting allocation satisfies FP1, FP2, FP3′, FP4 and FP5 with respect to `(k, u = j, v = i)`,
where FP3′ is: for every agent `p ∉ {u, k}`, `X'_k ∩ E_{k,p} = b_{p,k}`.

**Formalization Note.** This supersedes `EFXMultigraph.lemma_G_3`. The paper's FP3 ("for any
`p ≠ u`, `k` does not possess the unit bundle `a_{k,p}`") speaks about labelled unit bundles. The
predicate `FP3` compares sets of goods (`X'_k ∩ E_{k,p} ≠ a_{k,p}`), and it fails after (F1)
whenever the two labels `a_{k,p}` and `b_{p,k}` name the same set, because (F1) gives `k` the bundle
`b_{p,k}` from every `E_{k,p}`, `p ∉ {u, k}`. FP3′ states which labelled bundle `k` holds; it implies
that `k` possesses `a_{k,p}` (as a set) only if `a_{k,p} = b_{p,k}`. -/
theorem lemma_G_3_v2 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsHeightOne U X) (i j k : Fin n)
    (hk : ¬ IsResented U X k) (hone : ∀ x, x ≠ k → HoldsAtMostOneUnit U X x)
    (hprop : ∀ p q, Resents U X p q → p ≠ k → MostResents U X p q →
      I.v p (Aset U X p ∪ X p) ≤ I.v p (U.a p q))
    (X' : Alloc n m) (hF1 : F1Result U X i j k X') :
    FP1 U X' ∧ FP2 U X' k ∧
      (∀ p, p ≠ j → p ≠ k → Holds I.graph X' k p (U.b p k)) ∧
      FP4 U X' j i ∧ FP5 U X' k j i := by sorry

end EFXMultigraph
