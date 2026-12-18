-- Prove2me | Theorems.hex_21.hex_cc.Thm_DemandTypeContracts_theorem_5_3_correctness
-- name    : DemandTypeContracts.theorem_5_3_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:23:15.959485+00:00
-- url     : https://prove2.me/theorems/21ccf936-a1f7-5569-ba74-e3ee0680232c
-- title:
--   Every run of Algorithm 1 outputs a demanded bundle (Theorem 5.3, part 1)
-- statement:
--   Let $V_n \subseteq \{-1,0,1\}^n$ be a demand cover, $f \in \mathrm{Ctype}(V_n)$ and $p \in \mathbb R^n$. Algorithm 1 sets
--   $$M = \max\{ f(S) : S \in A_{V_n}(\emptyset),\ S \neq \emptyset \},\qquad S_0 = \emptyset,$$
--   and for $i = 1,\dots,n$ chooses
--   $$S_i \in \arg\max_{T \in A_{V_n}(S_{i-1})} \Bigl( f(T) - \sum_{j \in T} p^i_j \Bigr),\qquad p^i_j = \begin{cases} p_j & j \le i,\\ M & j > i,\end{cases}$$
--   where $A_{V_n}(S) = \{S\}\cup\{T : \chi_T - \chi_S \in V_n\}$. Then for every choice of the maximizers (every resolution of ties) the output is demanded:
--   $$S_n \in D_f(p).$$
--
--   This is the correctness half of Theorem 5.3 of the source; the other half is the polynomial-time implementation.
--
--   **Formalization Note** A run is any `AlgorithmOneRun`: the value $M$ with its maximality property, and a trace of bundles satisfying the adjacency and argmax conditions at every stage.
-- source:
--   Baldwin, Dütting, Feldman, Schlesinger, Combinatorial Contracts Through Demand Types, arXiv:2604.15125v1, p. 19 Algorithm 1 and p. 20 Theorem 5.3 (output S ∈ D_f(p))

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Theorem 5.3 (p. 20), correctness part: every run of Algorithm 1, for
every resolution of the argmax ties, outputs a demanded bundle. -/
theorem theorem_5_3_correctness :
    ∀ {n : ℕ}, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
        ∀ R : AlgorithmOneRun V f p, IsDemanded f p R.output := by sorry

end DemandTypeContracts
