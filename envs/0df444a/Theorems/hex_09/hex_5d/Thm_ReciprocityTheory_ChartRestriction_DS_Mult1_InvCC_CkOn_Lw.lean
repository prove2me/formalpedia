-- Prove2me | Theorems.hex_09.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_CkOn_Lw
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_Lw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:51:49.227132+00:00
-- url     : https://prove2.me/theorems/095dc076-8a2a-5661-bd91-ed47ac05e2e7
-- title:
--   Inv CC: Ck On Lw
-- statement:
--   The Inv CC construction uses the Ck On Lw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L16-L26

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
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
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_Lw (q : List (Mat k r)) (hq : ∀ X ∈ q, inLie k r X) (m : ℕ) {f : Mat k r → ℂ}
    (hf : CkOn ((m + q.length : ℕ) : ℕ∞) (GV k r) f) : CkOn (m : ℕ∞) (GV k r) (q.foldr LdV f) := by sorry
