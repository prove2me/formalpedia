-- Prove2me | solution 1 for WeakCosmicCensorship.einstein_vacuum_contractions
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:20:33.718133+00:00
-- url     : https://prove2.me/submissions/3a47b92e-d74b-43b3-a1f0-eff583237dd5

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- In vacuum, both the normal-normal and the normal-tangential contractions of the Einstein tensor
vanish at a point, for any unit timelike normal. -/
theorem solution (g : MetricField) (x : Coords)
    (hvac : ∀ A B : Fin 4, ricci g A B x = 0) (n : Coords)
    (_hn : gip g x n n = -1) :
    (∑ A : Fin 4, ∑ B : Fin 4,
        (ricci g A B x - (1 / 2) * scalarCurvature g x * g x A B) * n A * n B = 0)
    ∧ (∀ v : Coords, (∑ A : Fin 4, ∑ B : Fin 4, g x A B * n A * v B = 0) →
        ∑ A : Fin 4, ∑ B : Fin 4,
          (ricci g A B x - (1 / 2) * scalarCurvature g x * g x A B) * n A * v B = 0) := by
  have hS : scalarCurvature g x = 0 := by
    simp [scalarCurvature, hvac]
  constructor
  · simp [hS, hvac]
  · intro v _
    simp [hS, hvac]

