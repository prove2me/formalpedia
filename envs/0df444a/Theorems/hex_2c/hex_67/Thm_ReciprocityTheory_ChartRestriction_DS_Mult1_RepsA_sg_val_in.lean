-- Prove2me | Theorems.hex_2c.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_sg_val_in
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.sg_val_in
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:18:27.44994+00:00
-- url     : https://prove2.me/theorems/2c675b9a-729f-4254-9c7f-9b284a97e7bd
-- title:
--   Reps A: sg val in
-- statement:
--   The Reps A construction uses the sg val in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L17-L18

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.sg_val_in {i : Fin (2 * r + k + 1)} (h : r ≤ i.val ∧ i.val ≤ r + k) : sg k r i = i := by sorry
