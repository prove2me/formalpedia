-- Prove2me | solution 1 for WeakCosmicCensorship.riemann_eq_zero_of_const
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:52:06.415038+00:00
-- url     : https://prove2.me/submissions/e44058e7-501f-49f6-9b40-1c9873b0b6f3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- A constant spacetime metric is flat: the Riemann tensor vanishes. -/
theorem solution (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) (x : Coords) :
    riemann (fun _ => G) a b c d x = 0 := by
  have hzero : ∀ i j k : Fin 4, christoffel (fun _ : Coords => G) i j k = fun _ => 0 := by
    intro i j k
    funext y
    simp [christoffel, pd]
  simp [riemann, hzero, pd]
