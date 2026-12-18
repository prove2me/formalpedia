-- Prove2me | Theorems.hex_2d.hex_32.Thm_StationaryBipMatching_proposal_tail_fixed_state
-- name    : StationaryBipMatching.proposal_tail_fixed_state
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:23:20.190367+00:00
-- url     : https://prove2.me/theorems/2d3281af-ab35-5a95-9cb4-0c0158a646ad
-- title:
--   Reward tail for pivotal proposals conditional on a queue state
-- statement:
--   Fix queue lengths $q_i$, an online type $j$, proposal probabilities $p_{ij}\in[0,1]$, and a positive reward threshold $w$. With fresh independent uniforms in decreasing-reward pivotal sampling, the probability that the selected reward reaches $w$ is
--   $$\Pr\{R\ge w\mid q\}=\min\!\left(1,\sum_{i:r_{ij}\ge w}q_i p_{ij}\right).$$
--   This conditional form applies before choosing a distribution for the queue state.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Claim 2.8 and proof, p. 8, and proof of Fact C.2, p. 30.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching

theorem StationaryBipMatching.proposal_tail_fixed_state {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) (j : Fin k) (q : Fin m → ℕ) (w : ℝ) (hw : 0 < w) :
    uniformLaw {u | w ≤ M.proposalReward p j q u} =
      ENNReal.ofReal (min 1 (∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), p i j * q i)) := by sorry
