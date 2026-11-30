-- Prove2me | Theorems.hex_18.hex_0c.Thm_PI_HwFix_Line_spec_blockEmb
-- name    : PI.HwFix.Line.spec_blockEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:59:16.211769+00:00
-- url     : https://prove2.me/theorems/180cbd54-d3c4-40cc-bfb3-b3b6c0f5f716
-- title:
--   Line: spec block Emb
-- statement:
--   The Line construction uses the spec block Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L29-L48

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

theorem PI.HwFix.Line.spec_blockEmb (τ σ : ι) (y : ι × Fin n × Fin n → ℂ) (F : MvPolynomial (Fin n × Fin n) ℂ) :
    spec τ y (Formalism.GradedWeylDivisibility.blockEmb ℂ σ F) = if σ = τ then F else C (eval (fun w => y (σ, w)) F) := by sorry
