-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.Fhw.diffAt_det
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T03:17:14.21296+00:00
-- url     : https://prove2.me/submissions/c5fe4a7f-7ecc-4f9c-9695-086d2d079f64

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_a5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuOfDifferentiableAt
import Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
import Definitions.hex_02.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeight
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Fhw
variable {n : ℕ}
theorem solution {𝕜 E : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {m : ℕ} (M : E → Matrix (Fin m) (Fin m) ℂ) {x : E}
    (h : ∀ i j, DifferentiableAt 𝕜 (fun y => M y i j) x) : DifferentiableAt 𝕜 (fun y => (M y).det) x := by
  simp only [Matrix.det_apply]
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_smul
  have key : ∀ s : Finset (Fin m), DifferentiableAt 𝕜 (fun y => ∏ i ∈ s, M y (σ i) i) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using differentiableAt_const (1 : ℂ)
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (h _ _).mul ih
  exact key _
