-- Prove2me | Theorems.hex_43.hex_21.Thm_AgnosticTNS_Aux_PAR_parallel_indices_combine
-- name    : AgnosticTNS.Aux.PAR.parallel_indices_combine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:44.817605+00:00
-- url     : https://prove2.me/theorems/43213957-4eb2-5e19-b382-c358b8287bc0
-- title:
--   Parallel virtual indices combine into one index of product dimension (Section 2.1, Remark 6.9)
-- statement:
--   This formalizes the convention of Section 2.1 and Remark 6.9 of Caro–McHugh–Strelchuk: "If several virtual indices join the same pair of vertices, they can be combined into a single index whose dimension is their product", without changing the represented state or state class.
--
--   Let $G=([n],E)$ be a simple graph. Suppose each edge $e$ carries $m(e)$ parallel virtual indices of dimensions $q_e(1),\dots,q_e(m(e))$. A tensor network on this multigraph has, at each vertex $v$, a tensor $\varphi[v]$ with one physical index $i_v\in[d]$ and all the parallel virtual indices of the edges incident to $v$. Its contraction is
--   $$
--   \psi_{i_1,\dots,i_n}=\sum_{(j_{e,k})}\ \prod_{v\in[n]}\varphi[v]_{i_v}\bigl((j_{e,k})_{e\ni v,\,k\le m(e)}\bigr),
--   $$
--   where $j_{e,k}$ ranges over $[q_e(k)]$.
--
--   A vector $\psi$ is a normalised contraction of such a multigraph network if and only if it lies in $S_d(G,w)$ for the combined dimensions
--   $$
--   w(e)=\prod_{k=1}^{m(e)}q_e(k).
--   $$
--
--   In particular, the simple weighted graphs used throughout the paper describe the same states as networks with parallel virtual indices, e.g. those created by repeated rerouting in Section 6.
--
--   **Formalization Note** $S_d(G,w)$ is the platform definition `AgnosticTNS.TNS`. The multigraph contraction is written out inline, with the parallel indices on an edge indexed by `Fin (m e)`. An edge with $m(e)=0$ has combined dimension $1$ (the empty product).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Section 2.1 ('If several virtual indices join the same pair of vertices, they can be combined into a single index whose dimension is their product'), p.11, and Remark 6.9 (Parallel virtual indices), p.50

import Mathlib
import Definitions.hex_02.hex_c6.Def_AgnosticTNS_TNS
open Classical
open AgnosticTNS

namespace AgnosticTNS.Aux.PAR

theorem parallel_indices_combine {n d : ℕ} (G : SimpleGraph (Fin n)) (m : G.edgeSet → ℕ)
    (q : (e : G.edgeSet) → Fin (m e) → ℕ) (ψ : (Fin n → Fin d) → ℂ) :
    ψ ∈ TNS d G (fun e => ∏ k, q e k) ↔
      ((∃ φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
          (k : Fin (m ⟨e.1, G.incidenceSet_subset v e.2⟩)) →
            Fin (q ⟨e.1, G.incidenceSet_subset v e.2⟩ k)) → ℂ,
        ψ = fun i => ∑ j : (e : G.edgeSet) → (k : Fin (m e)) → Fin (q e k),
          ∏ v : Fin n, φ v (i v) (fun e => j ⟨e.1, G.incidenceSet_subset v e.2⟩)) ∧
        ∑ x, ‖ψ x‖ ^ 2 = 1) := by sorry

end AgnosticTNS.Aux.PAR
