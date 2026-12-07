-- Prove2me | solution 2 for GlobalTheory.GLm.MirStep.E_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:35.062694+00:00
-- url     : https://prove2.me/submissions/7f66cbda-194f-4bbc-a335-a715739c2aeb

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Matrix
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirStep
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
theorem solution (h : Gn g m) (v) : (E h v)⁻¹ = E h⁻¹ (-(((h⁻¹ : Gn g m) : Mt g m) *ᵥ v)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
