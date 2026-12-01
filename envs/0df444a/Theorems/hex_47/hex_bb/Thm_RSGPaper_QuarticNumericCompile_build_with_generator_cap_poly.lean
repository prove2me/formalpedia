-- Prove2me | Theorems.hex_47.hex_bb.Thm_RSGPaper_QuarticNumericCompile_build_with_generator_cap_poly
-- name    : RSGPaper.QuarticNumericCompile.build_with_generator_cap_poly
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T21:09:26.380162+00:00
-- url     : https://prove2.me/theorems/47bb168c-3524-551a-ad53-eeadce5c7250
-- title:
--   Polynomial time for the generator-capped padded encoder
-- statement:
--   The numeric encoder for the fourth-root reduction is polynomial time in the padded input when it emits the shorter generating list.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and its proof

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
set_option autoImplicit false
set_option maxRecDepth 8000

theorem RSGPaper.QuarticNumericCompile.build_with_generator_cap_poly :
OAI.MetricKMedian.Binary.Automatic.Poly RSGPaper.QuarticNumericCompile.buildWithCap := by sorry
