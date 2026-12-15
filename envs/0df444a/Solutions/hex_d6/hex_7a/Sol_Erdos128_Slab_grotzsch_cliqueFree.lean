-- Prove2me | solution 1 for Erdos128.Slab.grotzsch_cliqueFree
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:48:29.485183+00:00
-- url     : https://prove2.me/submissions/265a856e-d843-4ade-9de4-f00115d8c299

import Mathlib
import Definitions.hex_94.hex_15.Def_E128_Grotzsch

section
namespace Erdos128.Slab

open Finset

theorem grotzsch_no_triangle : ∀ a b c : Fin 11,
    grotzsch.Adj a b → grotzsch.Adj a c → grotzsch.Adj b c → False := by decide

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
theorem solution : grotzsch.CliqueFree 3 := by
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
  exact grotzsch_no_triangle a b c hab hac hbc
