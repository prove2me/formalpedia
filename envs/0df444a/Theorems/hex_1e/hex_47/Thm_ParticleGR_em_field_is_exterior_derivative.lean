-- Prove2me | Theorems.hex_1e.hex_47.Thm_ParticleGR_em_field_is_exterior_derivative
-- name    : ParticleGR.em_field_is_exterior_derivative
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T17:26:51.393027+00:00
-- url     : https://prove2.me/theorems/1e476deb-32fc-5829-a741-4bb83ce54250
-- title:
--   Goal — the EM field is the exterior derivative (metric-independent)
-- statement:
--   The note's central provable identity: the antisymmetrized covariant derivative of the EM potential equals its exterior derivative, ∇_α A_β - ∇_β A_α = ∂_α A_β - ∂_β A_α = F_αβ. The EM field tensor is metric-independent (lower indices) because the Levi-Civita connection is torsion-free. This is the precise fact behind F_αβ appearing in the symplectic form.
-- source:
--   https://assumptionsofphysics.org/problems/004-ParticleGR ; https://github.com/assumptionsofphysics/assumptionsofphysics/blob/master/Notes/2018-ParticleGR/ParticleGravitation.tex

import Mathlib
import Definitions.hex_e1.hex_f0.Def_ParticleGR_Framework

namespace ParticleGR
theorem em_field_is_exterior_derivative (M : Metric) (A : ST → Fin 4 → ℝ) (x : ST) (α β : Fin 4) :
    covD M A x α β - covD M A x β α = pd (fun x => A x β) x α - pd (fun x => A x α) x β := by sorry
end ParticleGR
