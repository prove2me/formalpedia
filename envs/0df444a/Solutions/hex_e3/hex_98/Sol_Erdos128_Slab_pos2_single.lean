-- Prove2me | solution 1 for Erdos128.Slab.pos2_single
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:48:29.319674+00:00
-- url     : https://prove2.me/submissions/7b629f19-f237-43d3-afb1-147d5a29b3b7

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
theorem solution : ∀ S : Finset (Fin 5), S.card = 1 → ∀ i s,
    pos2 S i s = i ∨ pos2 S i s = i + 2 ∨ pos2 S i s = i + 1 := by decide
