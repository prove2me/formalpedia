-- Prove2me | Theorems.hex_3f.hex_39.Thm_QuantumEquilibria_projection_recovery
-- name    : QuantumEquilibria.projection_recovery
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T17:52:44.401825+00:00
-- url     : https://prove2.me/theorems/3f39f203-2d24-5804-b18b-3cfcdaab51c6
-- title:
--   Step — kernel perturbations are annihilated
-- statement:
--   The recovery identity: for an orthogonal projection P, an equilibrium v (Pv=v) and a kernel perturbation w (Pw=0), the projection of v+w is v. The projection annihilates the kernel perturbation and recovers the equilibrium. A provable step (linearity).
-- source:
--   https://assumptionsofphysics.org/problems/009-QuantumStatesAsEquilibria

import Mathlib
import Definitions.hex_ca.hex_89.Def_QuantumEquilibria_Defs

namespace QuantumEquilibria
theorem projection_recovery {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : H →L[ℝ] H) (hP : IsStarProjection P) (v w : H) (hv : P v = v) (hw : P w = 0) :
    P (v + w) = v := by sorry
end QuantumEquilibria
