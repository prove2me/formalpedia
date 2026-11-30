-- Prove2me | solution 1 for SYK.couplingScale_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:44.026795+00:00
-- url     : https://prove2.me/submissions/db1fe965-27a8-48ea-817f-d9e3858e2e21

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder

set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open MeasureTheory
open ProbabilityTheory
open SYK
namespace SYK
theorem _root_.solution (P : Params) :
    couplingScale P ^ 2 = (P.q - 1).factorial / (P.N : ℝ) ^ (P.q - 1) := by
  exact Real.sq_sqrt (by positivity)
end SYK
