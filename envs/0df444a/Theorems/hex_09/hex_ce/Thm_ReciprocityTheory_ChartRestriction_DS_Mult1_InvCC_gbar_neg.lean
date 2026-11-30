-- Prove2me | Theorems.hex_09.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_gbar_neg
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.gbar_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:48:11.493756+00:00
-- url     : https://prove2.me/theorems/09ce6164-9b6d-50c1-9dc6-613b7fc97768
-- title:
--   Inv CC: gbar neg
-- statement:
--   The Inv CC construction uses the gbar neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L149-L150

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.gbar_neg (A : Mat k r) : gbar k r γ (-A) = -gbar k r γ A := by sorry
