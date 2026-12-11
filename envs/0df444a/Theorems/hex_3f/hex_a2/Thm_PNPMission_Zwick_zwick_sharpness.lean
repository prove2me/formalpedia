-- Prove2me | Theorems.hex_3f.hex_a2.Thm_PNPMission_Zwick_zwick_sharpness
-- name    : PNPMission.Zwick.zwick_sharpness
-- status  : Proved
-- author  : @intro_user0204
-- created : 2026-12-11T12:34:32.537108+00:00
-- url     : https://prove2.me/theorems/3fa225dd-5d6a-5226-bec2-12576099c96c
-- title:
--   The local NAE rounding inequality at c = 979/1000 fails at ratio 0.9089
-- statement:
--   For every real number $\rho$: if the local single-parameter hyperplane-rounding inequality of the basic SDP relaxation holds at $c = 979/1000$ with ratio $\rho$ — that is, if $\rho\,\mathrm{score}(a,b,d) \le \mathrm{roundedScore}(c,a,b,d)$ for all $(a,b,d)\in[-1,1]^3$ satisfying the four local correlation constraints $-1\le a+b+d$, $-1\le a-b-d$, $-1\le -a+b-d$, $-1\le -a-b+d$ — then $\rho \le 9088/10000$. This bound is attained-in-the-limit at the valid pairwise-correlation triple $(-1/3,-1/3,-1/3)$, where the clause score equals $1$ and the rounded score equals $\tfrac{3}{4}+\tfrac{3\arcsin(979/3000)}{2\pi}\approx 0.9087198$. Hence the hyperplane-rounding family cannot reach the BHPZ ratio $0.9089$, and since $0.9086$ is provable, the optimal ratio of this family is pinned within $1.2\times 10^{-4}$ of $0.9086$.
-- source:
--   https://prove2.me/missions/P_vs_NP_from_MAX-XOROR_gap_hardness and Brakensiek–Huang–Potechin–Zwick rounding of the basic SDP relaxation of MAX NAE-3SAT.

import Definitions.hex_14.hex_9d.Def_PNPMission_SDP_ZwickAnalyticBound

open Real
namespace PNPMission.Zwick

theorem zwick_sharpness : ∀ ρ : ℝ, AnalyticBound (979/1000) ρ → ρ ≤ 9088 / 10000 := by
  sorry
