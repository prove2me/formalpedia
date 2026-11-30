-- Prove2me | Theorems.hex_37.hex_8c.Thm_PI_RhsWLim_W_PH_lintegral_polar
-- name    : PI.RhsWLim.W.PH.lintegral_polar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:26:56.981853+00:00
-- url     : https://prove2.me/theorems/378c233e-768a-59dd-b1ab-ff3683fc68db
-- title:
--   PH: lintegral polar
-- statement:
--   The PH construction uses the lintegral polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedLimitGauge/PolarHyp.lean#L79-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedLimitGauge/PolarHyp.lean#L79-L91

import Mathlib
import Definitions.hex_ae.hex_dc.Def_Formalism_PeriodIntegrals_RhsWLim
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_da.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PolarHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
open PI PI.RhsWLim PI.RhsWLim.W PI.RhsWLim.W.PH

theorem PI.RhsWLim.W.PH.lintegral_polar (Ψ : ℂ → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ ζ, Ψ ζ = ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal R *
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, Ψ (R * (Real.cos φ + Real.sin φ * Complex.I)) := by sorry
