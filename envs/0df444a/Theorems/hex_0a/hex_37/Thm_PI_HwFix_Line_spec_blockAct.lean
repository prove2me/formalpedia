-- Prove2me | Theorems.hex_0a.hex_37.Thm_PI_HwFix_Line_spec_blockAct
-- name    : PI.HwFix.Line.spec_blockAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:30:47.415051+00:00
-- url     : https://prove2.me/theorems/0a374d2a-962c-4f47-acae-13f674f4b0ad
-- title:
--   Line: spec block Act
-- statement:
--   The Line construction uses the spec block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L75-L85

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

theorem PI.HwFix.Line.spec_blockAct (τ : ι) (y : ι × Fin n × Fin n → ℂ) (G : ι → Matrix (Fin n) (Fin n) ℂ)
    (hG : ∀ σ, σ ≠ τ → G σ = 1) (P : Pol ℂ ι n) :
    spec τ y (Formalism.GradedWeylDivisibility.blockAct ℂ G P) = Formalism.GradedWeylDivisibility.rowAct ℂ (G τ) (spec τ y P) := by sorry
