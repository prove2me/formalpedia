-- Prove2me | Theorems.hex_39.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_et_out
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.et_out
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:49:56.54024+00:00
-- url     : https://prove2.me/theorems/39baa09a-1c39-5435-b2e1-309db68fbbba
-- title:
--   Reps A: et out
-- statement:
--   The Reps A construction uses the et out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L136-L137

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_a0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsA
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
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.et_out {j : Fin (2 * r + k + 1)} (hj : ¬ (r ≤ j.val ∧ j.val ≤ r + k)) : et k r j = 1 := by sorry
