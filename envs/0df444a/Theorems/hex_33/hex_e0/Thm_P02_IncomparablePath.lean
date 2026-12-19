-- Prove2me | Theorems.hex_33.hex_e0.Thm_P02_IncomparablePath
-- name    : P02_IncomparablePath
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:32:07.3534+00:00
-- url     : https://prove2.me/theorems/33e057e8-3df3-5713-8e7f-f7aa336630ef
-- title:
--   Comparison with a fixed point is preserved along incomparability paths
-- statement:
--   Let R be a transitive relation. For incomparable x and z each comparable with v, R(x,v) holds if and only if R(z,v) holds. More generally, suppose every point t satisfying C has R(t,v) or R(v,t). If a path in C from x to y has incomparable consecutive points, then R(x,v) holds if and only if R(y,v) holds. No incomparability condition is imposed on nonconsecutive points.
-- source:
--   Historical P13 workbench A/P02-incomparable-block-orientation-205300/Proof.lean, P02Blocks.noFlip and P02Blocks.pathOrientation (SHA-256 d08c0c02fd0c01c15c5bd7b339794668cc4bf683c9d147b7c25890b4c4ad3337). Scope from README.md.

import Definitions.hex_a6.hex_d5.Def_P02_IncomparablePathModel

theorem P02_IncomparablePath : P02Blocks.Statement := by sorry
