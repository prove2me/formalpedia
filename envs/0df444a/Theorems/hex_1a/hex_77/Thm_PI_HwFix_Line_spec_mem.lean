-- Prove2me | Theorems.hex_1a.hex_77.Thm_PI_HwFix_Line_spec_mem
-- name    : PI.HwFix.Line.spec_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:56:27.505875+00:00
-- url     : https://prove2.me/theorems/1a775cfd-d751-4eee-b477-7fc872493d59
-- title:
--   Line: spec mem
-- statement:
--   The Line construction uses the spec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L62-L73

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem PI.HwFix.Line.spec_mem (lam : ι → DomWeight n) (τ : ι) (y : ι × Fin n × Fin n → ℂ) (v : VV ℂ lam) :
    spec τ y v.1 ∈ nablaSq ℂ n (lam τ) := by sorry
