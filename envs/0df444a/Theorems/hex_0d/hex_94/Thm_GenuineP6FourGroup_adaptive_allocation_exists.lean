-- Prove2me | Theorems.hex_0d.hex_94.Thm_GenuineP6FourGroup_adaptive_allocation_exists
-- name    : GenuineP6FourGroup.adaptive_allocation_exists
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:04:37.862622+00:00
-- url     : https://prove2.me/theorems/0d945be1-92f1-52ab-a00e-1b36b13b751e
-- title:
--   Adaptive genuine P₆ allocation for four head groups
-- statement:
--   For every nonnegative real vector y indexed by the ten stage-6 heads, if its total mass is 1 and the mass in each of the four frozen head groups A={14,25,35}, B={23,15,45}, C={13,24}, and D={12,34} is at most 1/2, there exists a nonnegative real-weight law supported on genuine P₆ insertion words with one of four frozen prefixes. The law has total mass 1, its stage-4 marginal assigns mass 1/2 to edge 12 and 1/2 to edge 13, its stage-5 marginal assigns mass 1/2 to edge 23 and 1/2 to edge 14, and its stage-6 head marginal is exactly y. The frozen prefixes q00=(12,23), q10=(13,23), q01=(12,14), q11=(13,14) allow head groups A∪C, A∪D, B∪C, B∪D respectively. Other genuine words exist, but cannot have positive weight under the stated frozen stage-4/5 marginals.
-- source:
--   V3-C07; pn2-four-group-head-adaptive-witness-v3, source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Definitions.hex_38.hex_24.Def_T69LegacyP6Allocation

theorem GenuineP6FourGroup.adaptive_allocation_exists : GenuineP6FourGroup.AdaptiveAllocationStatement := by sorry
