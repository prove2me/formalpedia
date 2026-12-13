-- Prove2me | solution 1 for Erdos910.Rudin.Plane.bad_interior
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:30:42.013513+00:00
-- url     : https://prove2.me/submissions/7270a3a8-793d-437c-8f1b-9efe8482219c

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
open Fin.CommRing
theorem solution (k : ℕ) (r : Fin 3) :
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link 0) ∨
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link (stage k).m) ∨
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link ((stage k).L - 1)) := by
  have h := pt_mem (base planeHomeomorph) r k
  generalize r - (k : Fin 3) = r' at h
  fin_cases r'
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
