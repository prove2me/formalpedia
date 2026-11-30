-- Prove2me | solution 1 for QEC.Coding.BDL26RandomPerturbation.triangleQuery_correct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T14:52:10.342018+00:00
-- url     : https://prove2.me/submissions/83bebccc-6e01-4c14-9c17-5c519c10c46e

import Definitions.hex_1b.hex_c6.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_TriangleDecision
import Definitions.hex_e6.hex_88.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ExactRealProgram
import Theorems.hex_d4.hex_1d.Thm_QEC_Coding_BDL26RandomPerturbation_triangleQueryProgram_correct
import Theorems.hex_04.hex_53.Thm_QEC_Coding_BDL26RandomPerturbation_RealExpr_run_value
import Theorems.hex_7b.hex_b6.Thm_QEC_Coding_BDL26RandomPerturbation_RealTest_run_value

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open scoped InnerProductSpace BigOperators
namespace QEC.Coding.BDL26RandomPerturbation
theorem _root_.solution (a : Fin 3 → Space) (z : Space) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (triangleQuery a z ρ).1 = true ↔
      ∃ y ∈ convexHull ℝ (Set.range a), dist y z ≤ ρ := by
  rw [triangleQuery,RealTest.run_value,triangleQueryProgram_correct a z hρ]
end QEC.Coding.BDL26RandomPerturbation
