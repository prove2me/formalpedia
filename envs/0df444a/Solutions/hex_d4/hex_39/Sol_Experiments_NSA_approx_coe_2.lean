-- Prove2me | solution 2 for Experiments.NSA.approx_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:08.787494+00:00
-- url     : https://prove2.me/submissions/6d58872c-ac0e-4b1f-b0d6-9d62b93abb0a

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Experiments_Ultrapower
set_option autoImplicit true
open Filter Set
open scoped Topology
noncomputable section
open Experiments Experiments.NSA
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
theorem solution {u v : ℕ → E} :
    (u : Hyp E) ≈ₕ (v : Hyp E) ↔ Tendsto (fun n => u n - v n) (hyperfilter ℕ) (𝓝 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
