-- Prove2me | solution 2 for QEC.Coding.BDL26RandomPerturbation.countedMasterKeyQuery_original
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:32:06.05611+00:00
-- url     : https://prove2.me/submissions/acdea241-160f-4709-a38c-d49ae9047559

import Definitions.hex_6b.hex_40.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_JointExecution
import Definitions.hex_7f.hex_d2.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ActualExecutionCost
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Definitions.hex_93.hex_20.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountedCostMeasurability
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open BDL26FiniteTannerSquare
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory
open scoped ENNReal
theorem solution (P : TannerSquarePresentation) (J : Vertex P → Space)
    (r : ℝ) (e : Event P J r) :
    countedMasterKeyQuery P (eventToMaster P J r e) = eventKeyQuery P J r e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
