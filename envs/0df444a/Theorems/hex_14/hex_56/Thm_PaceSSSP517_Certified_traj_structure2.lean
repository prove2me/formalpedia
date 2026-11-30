-- Prove2me | Theorems.hex_14.hex_56.Thm_PaceSSSP517_Certified_traj_structure2
-- name    : PaceSSSP517.Certified.traj_structure2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:51:49.734365+00:00
-- url     : https://prove2.me/theorems/14565b10-df44-475d-a5bb-d8ef6f86d398
-- title:
--   Bookkeeping invariants of the PACE trajectory (connected spanner)
-- statement:
--   Structural invariants of the virtual PACE trajectory.
--
--   For any finite sequence of samples $F_1,F_2,\dots$ consider the deterministic virtual run obtained by applying the round update of Algorithm 1 to them in order. Then:
--
--   1. after $i$ samples there are exactly $i$ round records, and the records of a prefix of the samples are the corresponding prefix of the records;
--   2. the run on the first $i+1$ samples is one round update of the run on the first $i$ samples;
--   3. the retained edge set grows by the round's tree and its stored violators: $P_{i+1}=P_i\cup T_{i+1}\cup B^{\mathrm{stored}}_{i+1}$, so it is monotone, and it stays inside $E$ when the spanner $H\subseteq E$ is connected;
--   4. if the budget $s$ is nonnegative then $s/2\le s_r\le s$;
--   5. every edge weight satisfies $q_e\ge1$, every multiplier satisfies $\mu_j\ge1$ and every potential increment satisfies $c_j\ge0$;
--   6. if $E\neq\emptyset$ then $Q^{(r)}>0$ and $$Q^{(r)}=\sum_{e\in E}q^{(r)}_e .$$
--
--   These are the bookkeeping facts used throughout Section 3.2 and Appendix A (e.g. $s/2\le s_r\le s$ at the start of A.3, and the potential identity of A.4).
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 6 (Algorithm 1 and the paragraph after it); p. 17, start of Appendix A ($s/2\le s_r\le s$); p. 18, A.4

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem traj_structure2 {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (Fs : List (Finset (Edge n))) :
    let traj := fun (L : List (Finset (Edge n))) => trajectory G H s₀ k ε L
    (traj Fs).rounds.length = Fs.length ∧
    (∀ i ≤ Fs.length, (traj (Fs.take i)).rounds = (traj Fs).rounds.take i) ∧
    (∀ i < Fs.length, traj (Fs.take (i + 1)) = advance G H s₀ k ε (traj (Fs.take i)) (Fs.getD i ∅)) ∧
    (∀ i < Fs.length, pinned G (traj (Fs.take (i + 1))) =
      pinned G (traj (Fs.take i)) ∪ (roundAt (traj Fs).rounds (i + 1)).tree ∪
        (roundAt (traj Fs).rounds (i + 1)).bulkPins) ∧
    (∀ i j, i ≤ j → pinned G (traj (Fs.take i)) ⊆ pinned G (traj (Fs.take j))) ∧
    (H ⊆ G.edges → Connected H → pinned G (traj Fs) ⊆ G.edges) ∧
    (0 ≤ budget n k ε → budget n k ε / 2 ≤ (traj Fs).rate) ∧ (traj Fs).rate ≤ budget n k ε ∧
    (∀ e, 1 ≤ edgeWeight G (traj Fs) e) ∧
    (∀ t ∈ (traj Fs).rounds, 1 ≤ t.mu ∧ 0 ≤ t.c) ∧
    (G.edges.Nonempty → 0 < (traj Fs).Q ∧ (traj Fs).Q = ∑ e ∈ G.edges, edgeWeight G (traj Fs) e) := by sorry

end PaceSSSP517.Certified
