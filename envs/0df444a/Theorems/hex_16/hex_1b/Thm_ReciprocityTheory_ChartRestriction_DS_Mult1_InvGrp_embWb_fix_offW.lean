-- Prove2me | Theorems.hex_16.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_embWb_fix_offW
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.embWb_fix_offW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:25:43.467641+00:00
-- url     : https://prove2.me/theorems/161bcc17-92c1-5752-9432-ef2e08cafb58
-- title:
--   Inv Grp: emb Wb fix off W
-- statement:
--   The Inv Grp construction uses the emb Wb fix off W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L76-L81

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.embWb_fix_offW (v : Fin (2 * r + k + 1) → ℂ) (hv : ∀ j, isW k r j → v j = 0) :
    embWb k r γ *ᵥ v = v := by sorry
