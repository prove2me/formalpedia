-- Prove2me | solution 1 for Malliavin.BrownianIteratedConstruction.purePowerRecurrence_iff_fullMixedInner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:39:59.007139+00:00
-- url     : https://prove2.me/submissions/b3c2bf2c-5d26-4dfd-91e3-5fc46743abe2

import Definitions.hex_ac.hex_87.Def_Malliavin_BrownianWickIsometry
import Definitions.hex_9c.hex_30.Def_Malliavin_BrownianPurePowerRecurrence
import Definitions.hex_e5.hex_5c.Def_Malliavin_BrownianWickPurePowerComparison
import Theorems.hex_18.hex_54.Thm_Malliavin_BrownianIteratedConstruction_wickPurePowerMixedInnerIdentity_iff_higher
import Theorems.hex_d3.hex_70.Thm_Malliavin_BrownianIteratedConstruction_purePowerRecurrence_iff_mixedInner

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin Malliavin.BrownianIteratedConstruction
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
namespace Malliavin.BrownianIteratedConstruction
theorem _root_.solution
    (hB : IsPreBrownianReal B P) (hsm : ∀ t, StronglyMeasurable (B t)) :
    BrownianPurePowerHermiteRecurrence hB ↔
      BrownianWickPurePowerMixedInnerIdentity hB := by
  calc
    BrownianPurePowerHermiteRecurrence hB ↔
        BrownianHigherWickPurePowerMixedInnerIdentity hB :=
      purePowerRecurrence_iff_mixedInner hB hsm
    _ ↔ BrownianWickPurePowerMixedInnerIdentity hB :=
      (wickPurePowerMixedInnerIdentity_iff_higher hB hsm).symm
end Malliavin.BrownianIteratedConstruction
