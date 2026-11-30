-- Prove2me | Theorems.hex_17.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_gbar_exp
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.gbar_exp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:48:09.239134+00:00
-- url     : https://prove2.me/theorems/172ea49b-3bc6-50c0-b317-708e46f94c0d
-- title:
--   Inv CC: gbar exp
-- statement:
--   The Inv CC construction uses the gbar exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L188-L191

import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det)
include hE

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.gbar_exp (A : Mat k r) : gbar k r γ (NormedSpace.exp A) = NormedSpace.exp (gbar k r γ A) := by sorry
