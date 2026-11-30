-- Prove2me | Theorems.hex_2c.hex_45.Thm_PI_OmLocU_split_prod
-- name    : PI.OmLocU.split_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:46:56.785178+00:00
-- url     : https://prove2.me/theorems/2c4599f9-82a6-5246-8072-ec4582dfb453
-- title:
--   Om Loc U: split prod
-- statement:
--   The Om Loc U construction uses the split prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CountUOfRed.lean#L67-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CountUOfRed.lean#L67-L88

import Mathlib
import Definitions.hex_91.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRAddSmul
import Definitions.hex_a7.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_FFInert2Holds
import Definitions.hex_76.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open PI.VolStabSW PI.OmLocU.CntFF
open scoped TensorProduct

theorem PI.OmLocU.split_prod (q : ℝ) (hq : 0 < q) (n a : ℕ) (ha : a ≤ n) :
    (∏ i : Fin a, (q ^ n - q ^ (i : ℕ))) * q ^ (a * (n - a)) =
      q ^ (2 * n * a - a ^ 2) * ∏ i ∈ Finset.Icc (n - a + 1) n, (1 - (1 : ℝ) ^ i * q ^ (-(i : ℤ))) := by sorry
