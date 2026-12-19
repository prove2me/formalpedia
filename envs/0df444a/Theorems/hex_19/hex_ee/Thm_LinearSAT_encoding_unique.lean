-- Prove2me | Theorems.hex_19.hex_ee.Thm_LinearSAT_encoding_unique
-- name    : LinearSAT.encoding_unique
-- status  : Proved
-- author  : @kaoru123XD
-- created : 2026-12-19T01:09:38.837687+00:00
-- url     : https://prove2.me/theorems/19eeaa3c-4ce0-5398-a592-ae80731c613b
-- title:
--   Unique decoding of a formula followed by arbitrary bits
-- statement:
--   Let $E$ be the specified prefix code for finite formulas, with self-delimiting natural numbers and a fixed arity for each tag. For all formulas $f,g$ and all finite bit strings $u,v$,
--
--   $$
--   E(f)u=E(g)v\quad\Longrightarrow\quad f=g\ \land\ u=v.
--   $$
--
--   This includes empty suffixes and suffixes that themselves begin with valid formulas. A parser can therefore expose the remaining input without introducing ambiguity at any subtree boundary.
-- source:
--   Research target 1, a prefix property of the chosen encoding. Václav Rozhoň, TCS500 Atlas, edition 59bcdc22, Group A, RAM.lean, AtlasA.RAM.BF, BF.enc, BF.val, restricted, step, packed and run. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean

import Definitions.hex_c3.hex_49.Def_LinearSAT_Core

open AtlasA AtlasA.RAM

theorem LinearSAT.encoding_unique (f g : BF) (u v : Bits)
    (h : f.enc ++ u = g.enc ++ v) :
    f = g ∧ u = v := by sorry
