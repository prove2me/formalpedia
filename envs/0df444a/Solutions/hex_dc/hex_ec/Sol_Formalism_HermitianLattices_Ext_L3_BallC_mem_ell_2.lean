-- Prove2me | solution 2 for Formalism.HermitianLattices.Ext.L3.BallC.mem_ell
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:59.896668+00:00
-- url     : https://prove2.me/submissions/050d9425-6815-4b0f-a080-afbb15951c7e

import Mathlib
import Definitions.hex_89.hex_3c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_VolumeNormSqLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.BallC
variable {M : ℕ} (a : Fin M → ℝ)
theorem solution {z : Fin M → ℂ} : z ∈ ell a ↔ ∑ i, a i * Complex.normSq (z i) ≤ 1 := by 
  exact Iff.rfl
