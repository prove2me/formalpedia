-- Prove2me | Theorems.hex_35.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_wbE_smul
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.wbE_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:49:58.550604+00:00
-- url     : https://prove2.me/theorems/35eb52ef-2c32-5340-a416-9f405b3b01b9
-- title:
--   Reps A: wb E smul
-- statement:
--   The Reps A construction uses the wb E smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsB.lean#L180-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsB.lean#L180-L182

import Definitions.hex_a0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsA
import Definitions.hex_df.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.wbE_smul {r : ℕ} (a : ℂ) (v : Fin (k + 1) → ℂ) : wbE k r (a • v) = a • wbE k r v := by sorry
