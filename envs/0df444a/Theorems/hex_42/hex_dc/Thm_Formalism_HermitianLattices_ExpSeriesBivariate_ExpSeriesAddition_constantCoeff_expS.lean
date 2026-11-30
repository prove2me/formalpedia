-- Prove2me | Theorems.hex_42.hex_dc.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_constantCoeff_expS
-- name    : Formalism.HermitianLattices.ExpSeriesBivariate.ExpSeriesAddition.constantCoeff_expS
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:48:50.968004+00:00
-- url     : https://prove2.me/theorems/42dc8ecd-8248-4331-88b1-3b4c9fcd3fb8
-- title:
--   Exp Series Addition: constant Coeff exp S
-- statement:
--   The Exp Series Addition construction uses the constant Coeff exp S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/ExpSeries.lean#L145-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/ExpSeries.lean#L145-L152

import Mathlib
import Definitions.hex_50.hex_70.Def_Formalism_GL3MeanSquares_LegendreCoefficient
import Definitions.hex_a4.hex_b8.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_IntegralSubstVector
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.ExpSeriesBivariate Formalism.HermitianLattices.ExpSeriesBivariate.ExpSeriesAddition
open Finset Formalism.G Formalism.HermitianLattices.ExpSeriesBivariate
variable {σ K : Type} [Field K] [Algebra ℚ K]

theorem Formalism.HermitianLattices.ExpSeriesBivariate.ExpSeriesAddition.constantCoeff_expS (f : MvPowerSeries σ K) (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (expS f) = 1 := by sorry
