-- Prove2me | solution 2 for QEC.Semantics.Davies.spectralGibbsDensity_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:22:15.899263+00:00
-- url     : https://prove2.me/submissions/77d433de-071f-435e-9657-9f36389ee05d

import Definitions.hex_a8.hex_4a.Def_QEC_Semantics_Dynamics_Davies_Spectral
import Definitions.hex_ec.hex_3e.Def_QEC_Semantics_Dynamics_Davies_Stationarity
set_option autoImplicit false
open QEC QEC.Semantics QEC.Semantics.Davies
open Classical ThermalEncoding
open scoped BigOperators
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteQuantumSystem V]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem solution (b : OrthonormalBasis ι ℂ V)
    (e : ι → ℝ) (β : ℝ) :
    (spectralGibbsDensity b e β).toOperator = diagonal b (gibbsProbability β e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
