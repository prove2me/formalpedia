-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.ModelS.FFin.Eu_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:53:38.237765+00:00
-- url     : https://prove2.me/submissions/63e210a5-a5dc-433b-8477-4c1ff1b36567

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleKStable
import Definitions.hex_29.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddSingle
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.FFin
variable {n : ℕ}
theorem solution (s : Bool) (a b : Fin n) (f : Mat n → ℂ) (g : Mat n) :
    Eu s a b f g = (1 / 2 : ℂ) * (fderiv ℝ f g (g * Matrix.single a b 1) +
      (if s then -Complex.I else Complex.I) * fderiv ℝ f g (g * Matrix.single a b Complex.I)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold fderiv; try unfold Matrix.single; try unfold Complex.I; first | rfl | simp_all | ring | omega | grind | aesop)
