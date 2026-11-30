-- Prove2me | Theorems.hex_0b.hex_6c.Thm_PI_VolStabSW_SdTestInfW_testEx_fourier
-- name    : PI.VolStabSW.SdTestInfW.testEx_fourier
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:02:02.677185+00:00
-- url     : https://prove2.me/theorems/0b6c9050-75ce-58ef-97b7-4c445a5c1bc2
-- title:
--   Sd Test Inf W: test Ex fourier
-- statement:
--   The Sd Test Inf W construction uses the test Ex fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/SdTestInf.lean#L159-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/SdTestInf.lean#L159-L187

import Mathlib
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_11.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfAll
import Definitions.hex_24.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GradedPowerSeriesLemmas
import Definitions.hex_fd.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdTestInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open PI.VolStabSW.SdTestInfW
open MeasureTheory Complex Filter Topology
open scoped RealInnerProductSpace FourierTransform SchwartzMap ContDiff
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem PI.VolStabSW.SdTestInfW.testEx_fourier (μ : Measure W) [μ.IsAddHaarMeasure] (A : W ≃L[ℝ] W) :
    SdUniqW.TestEx μ (fun x y => (Real.fourierChar ⟪x, A y⟫ : ℂ)) := by sorry
