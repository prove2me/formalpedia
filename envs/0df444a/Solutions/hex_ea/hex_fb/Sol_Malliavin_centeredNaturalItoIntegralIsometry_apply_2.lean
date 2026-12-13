-- Prove2me | solution 2 for Malliavin.centeredNaturalItoIntegralIsometry_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:20.766003+00:00
-- url     : https://prove2.me/submissions/de9d0b54-7cf2-4f2d-b9fd-78203acf3222

import Mathlib
import Definitions.hex_cd.hex_86.Def_Malliavin_ElementaryIto
import Definitions.hex_c3.hex_d2.Def_Malliavin_PredictableDensity
import Definitions.hex_31.hex_2b.Def_Malliavin_ItoConstruction
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
omit [CompleteSpace W] [BorelSpace W]
theorem solution
    (hB : IsPreBrownianReal B P) (hsm : ∀ t, StronglyMeasurable (B t))
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›}
    (hnat : 𝓕 = Filtration.natural B hsm) (U : PredictableProcessL2 𝓕 P) :
    (centeredNaturalItoIntegralIsometry hB hsm hnat U : RandomL2 P) =
      naturalItoIntegral hB hsm hnat U := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold RandomL2; try unfold naturalItoIntegral; first | fun_prop | continuity | measurability | simp_all | aesop)
