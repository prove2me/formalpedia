-- Prove2me | Theorems.hex_41.hex_d0.Thm_PI_HasseOrdBdW_addPreservesExpCongruence
-- name    : PI.HasseOrdBdW.addPreservesExpCongruence
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:32.460033+00:00
-- url     : https://prove2.me/theorems/41d0e91f-d5dd-5ab2-8d2b-db864f50684f
-- title:
--   Hasse Ord Bd W: add Preserves Exp Congruence
-- statement:
--   The Hasse Ord Bd W construction uses the add Preserves Exp Congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/AddPreservesExpCongruence.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/AddPreservesExpCongruence.lean#L28-L36

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_c7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_AddPreservesExpCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem PI.HasseOrdBdW.addPreservesExpCongruence : S3 := by sorry
