-- Prove2me | Theorems.hex_37.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_psiD_one
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.psiD_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:26:09.691901+00:00
-- url     : https://prove2.me/theorems/370f11eb-d4f8-5128-88c6-5e01b3b20f11
-- title:
--   Be Equiv: psi D one
-- statement:
--   The Be Equiv construction uses the psi D one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L70-L78

import Definitions.hex_c0.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivA
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.psiD_one (D : RealPlaceData k r Wp Wp) (hF : BEFacts D) (hN1 : (1 : Mat k r) ∈ Nset k r) :
    psiD D 1 = 1 := by sorry
