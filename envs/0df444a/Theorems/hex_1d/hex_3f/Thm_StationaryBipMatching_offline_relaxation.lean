-- Prove2me | Theorems.hex_1d.hex_3f.Thm_StationaryBipMatching_offline_relaxation
-- name    : StationaryBipMatching.offline_relaxation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:35.391227+00:00
-- url     : https://prove2.me/theorems/1d3fadbb-2573-526f-8070-11294a0b8c73
-- title:
--   The offline LP bounds the clairvoyant optimum
-- statement:
--   In a market with positive arrival and patience rates and nonnegative rewards, the long-run expected reward of a clairvoyant matching satisfies
--   $$\mathrm{OPT}_{\rm off}\le \mathrm{OPT}(\mathrm{TLP}_{\rm off}).$$
--   The LP retains the supply, subset-capacity and nonnegativity constraints and supplies the benchmark for Algorithm 3.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix E.1, p. 43, following (56).

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching DynStochMatching.Reward

theorem StationaryBipMatching.offline_relaxation {m k : ℕ} (M : Market m k) : M.optOff ≤ M.tlpOffValue := by sorry
