-- Prove2me | Theorems.hex_42.hex_b0.Thm_PI_VolSemiDirect_W_Cj_nnreal_eq_one_of_mul_self
-- name    : PI.VolSemiDirect.W.Cj.nnreal_eq_one_of_mul_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:54:48.211105+00:00
-- url     : https://prove2.me/theorems/42b08043-d03e-5716-8369-cf4d2ad2d33b
-- title:
--   Cj: nnreal eq one of mul self
-- statement:
--   The Cj construction uses the nnreal eq one of mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/NnrealEqOneOfMulSelf.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/NnrealEqOneOfMulSelf.lean#L78-L81

import Mathlib
import Definitions.hex_9e.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_MapPhiOfModM
import Definitions.hex_2e.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_NnrealEqOneOfMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Cj
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Measure
open scoped NNReal

theorem PI.VolSemiDirect.W.Cj.nnreal_eq_one_of_mul_self {x : ℝ≥0} (h : x * x = 1) : x = 1 := by sorry
