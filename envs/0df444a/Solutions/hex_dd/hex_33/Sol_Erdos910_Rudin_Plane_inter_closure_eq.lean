-- Prove2me | solution 1 for Erdos910.Rudin.Plane.inter_closure_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:42:40.379071+00:00
-- url     : https://prove2.me/submissions/149e377b-0db8-4d58-b832-e01737210586

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
import Theorems.hex_98.hex_4c.Thm_Erdos910_Rudin_Plane_closure_diff_carrier

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {S : Set E} {U : Section Q} (hU : U ∈ Q.G S) :
    S ∩ closure U.carrier = S ∩ U.carrier := by
  apply Subset.antisymm
  · rintro x ⟨hxS, hx⟩
    by_contra hxU
    have : x ∈ U.ends := by
      rw [← closure_diff_carrier]
      exact ⟨hx, fun h => hxU ⟨hxS, h⟩⟩
    exact hU.1.le_bot ⟨hxS, this⟩
  · exact inter_subset_inter_right _ subset_closure
