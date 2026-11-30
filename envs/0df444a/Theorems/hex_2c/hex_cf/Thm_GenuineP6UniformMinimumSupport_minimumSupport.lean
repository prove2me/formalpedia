-- Prove2me | Theorems.hex_2c.hex_cf.Thm_GenuineP6UniformMinimumSupport_minimumSupport
-- name    : GenuineP6UniformMinimumSupport.minimumSupport
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:19:26.383415+00:00
-- url     : https://prove2.me/theorems/2ccf9e00-9bd0-5d8c-92d6-06ac7e70db4c
-- title:
--   Minimum support for uniform genuine P6 stage marginals
-- statement:
--   Begin with the undirected triangle on labels 1, 2, 3 and insert vertices 4, 5, 6 sequentially by choosing an edge currently present, deleting it, and joining its two endpoints to the new vertex. Consider laws on exactly these genuine complete insertion histories, with nonnegative real weights, total mass 1, and zero weight off the genuine histories. In the frozen 19-coordinate order (stage 4: 12,13,23; stage 5: 12,13,14,23,24,34; stage 6: 12,13,14,15,23,24,25,34,35,45), require the stage-edge marginal to be uniform at each stage: 1/3 on each of the three stage-4 edges, 1/6 on each of the six stage-5 edges, and 1/10 on each of the ten stage-6 edges. The minimum number of positive-weight complete histories among all such laws is exactly 14: there exists such a law with support 14, and every such law has support at least 14. The claim is about nonnegative real-weight laws, not only rational-weight laws or equal-weight histories.
-- source:
--   PN2 V3-C18, REGISTRATION-PREP.md, section 'V3-C18 — uniform P6 stage marginals minimum support is 14', source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Definitions.hex_6c.hex_ec.Def_T69GenuineP6Support

theorem GenuineP6UniformMinimumSupport.minimumSupport : GenuineP6UniformMinimumSupport.MinimumSupportClaim := by sorry
