-- Prove2me | Theorems.hex_01.hex_d7.Thm_EFXMultigraph_lemma_D_1_dump
-- name    : EFXMultigraph.lemma_D_1_dump
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:26:12.030886+00:00
-- url     : https://prove2.me/theorems/01d7cc2a-e4eb-5f4e-9d18-5ff3f8189598
-- title:
--   Lemma D.1, dumping phase: a stuck allocation yields a complete EFX allocation
-- statement:
--   This is the **dumping phase** of Lemma D.1: once no update rule of the update phase applies, the remaining unit bundles can be distributed so that the result is a complete EFX allocation.
--
--   Let $X$ be a height-one allocation and let $(s,t)$ be a support pair of $X$ such that
--
--   1. every agent other than $t$ holds exactly one unit bundle, agent $t$ resents nobody, and $a_{t,s}$ is $t$'s most valuable unit bundle;
--   2. there are distinct agents $p^\star, q^\star \notin \{s,t\}$ such that $p^\star$ weak most-resents $q^\star$ (Definition 7.1);
--   3. **(C0)/(C1) are not applicable:** for every resent edge $p \to q$ we have $X_q \succeq_q b_{q,p} \cup A_q(X)$;
--   4. **(C2) is not applicable:** for all distinct $p, q \notin \{s,t\}$ such that $p$ weak most-resents $q$, $$X_t \succeq_t a_{t,p} \cup (B_t \setminus E_{t,p});$$
--   5. **(C3) is not applicable:** for every $r$ with $s \to r$ and all distinct $p, q \notin \{s,t\}$ such that $p$ weak most-resents $q$, $$X_r \succeq_r a_{r,p} \cup D_r(X) \cup b_{t,r};$$
--   6. **not main case A:** for distinct $k, i, \ell, j$ with $k \to i$, $\ell \to j$ and $D_j(X) \cup a_{j,k} \succ_j X_j$ we have $D_i(X) \cup a_{i,\ell} \preceq_i X_i$ (so that the function $R(i,j)$ of Definition 6.3 is well defined).
--
--   Then a complete EFX allocation can be computed in polynomial time (value-oracle model), namely by the dumping rules (i)–(vi) on pp. 43–44 of the paper.
--
--   **Formalization Note.** Condition 5 uses the set $a_{r,p} \cup D_r(X) \cup b_{t,r}$, which is contained in the paper's $a_{r,p} \cup (B_r \setminus b_{p,r})$ and is exactly what the envy bound on p. 45 needs: every good a weak-most-resenting root $p$ receives from $E_r$ lies in $a_{p,r}$, in $b_{t,r}$ (only for $p = p^\star$), or in a bundle of $E_{r,q}$ for a resented $q$ that $r$ values at most like $b_{q,r} \subseteq D_r(X)$. Using this smaller set makes the update rule (C3) well defined (the paper's bundle may intersect bundles held by agents not touched by (C3)).
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix D, proof of Lemma D.1, pp. 43-45 (Dumping Phase and Correctness of Dumping Phase); Definition 6.3 p. 17

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Dumping phase of Lemma D.1 (arXiv:2606.18665v1, pp. 43–45). Suppose `X` is height-one,
`(s, t)` is a support pair, every agent except `t` holds exactly one unit bundle, `t` resents
nobody and `a_{t,s}` is `t`'s most valuable unit bundle, there are distinct agents
`p⋆, q⋆ ∉ {s, t}` with `p⋆` weak most-resenting `q⋆`, and no update rule of the update phase
applies: (C0)/(C1) for every `p → q`, `X_q ⪰_q b_{q,p} ∪ A_q(X)`; (C2) for distinct
`p, q ∉ {s, t}` with `p` weak most-resenting `q`, `X_t ⪰_t a_{t,p} ∪ (B_t \ E_{t,p})`;
(C3) for `s → r` and such `p, q`, `X_r ⪰_r a_{r,p} ∪ D_r(X) ∪ b_{t,r}`; and we are not in main
case A (the second inequality of Definition 6.3 holds). Then a complete EFX allocation can be
computed in polynomial time. -/
theorem lemma_D_1_dump :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧
        (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧ (∀ y, ¬ Resents U X t y) ∧
        (∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t s)) ∧
        (∃ p' q' : Fin n, p' ≠ s ∧ p' ≠ t ∧ q' ≠ s ∧ q' ≠ t ∧ p' ≠ q' ∧
          WeakMostResents U X p' q') ∧
        (∀ p q, Resents U X p q → I.v q (U.b q p ∪ Aset U X q) ≤ I.v q (X q)) ∧
        (∀ p q, p ≠ s → p ≠ t → q ≠ s → q ≠ t → p ≠ q → WeakMostResents U X p q →
          I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) ≤ I.v t (X t)) ∧
        (∀ r p q, Resents U X s r → p ≠ s → p ≠ t → q ≠ s → q ≠ t → p ≠ q →
          WeakMostResents U X p q → I.v r (U.a r p ∪ Dset U X r ∪ U.b t r) ≤ I.v r (X r)) ∧
        (∀ k i l j, [k, i, l, j].Nodup → Resents U X k i → Resents U X l j →
          I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) →
          I.v i (Dset U X i ∪ U.a i l) ≤ I.v i (X i)) := by sorry

end EFXMultigraph
