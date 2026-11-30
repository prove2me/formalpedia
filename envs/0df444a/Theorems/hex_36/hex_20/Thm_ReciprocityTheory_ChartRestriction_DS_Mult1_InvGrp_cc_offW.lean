-- Prove2me | Theorems.hex_36.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_cc_offW
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.cc_offW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:59:28.626141+00:00
-- url     : https://prove2.me/theorems/3620c201-13b5-55a0-910f-16170ee1a433
-- title:
--   Inv Grp: cc off W
-- statement:
--   The Inv Grp construction uses the cc off W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L111-L115

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
variable {k r : ℕ}
variable (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
variable {γ}
variable (hE : IsUnit (embWb k r γ).det)
include hE

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.cc_offW (v : Fin (2 * r + k + 1) → ℂ) (hv : ∀ j, isW k r j → v j = 0) :
    cc γ v = fun i => conj (v i) := by sorry
