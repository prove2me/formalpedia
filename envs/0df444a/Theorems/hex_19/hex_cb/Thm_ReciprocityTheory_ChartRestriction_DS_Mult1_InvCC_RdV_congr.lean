-- Prove2me | Theorems.hex_19.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_RdV_congr
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.RdV_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:59:11.639694+00:00
-- url     : https://prove2.me/theorems/19cb97b3-a019-5c14-a343-5cbbcb3b83e4
-- title:
--   Inv CC: Rd V congr
-- statement:
--   The Inv CC construction uses the Rd V congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L285-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L285-L291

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
open Formalism.REAL
open Filter Topology
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.RdV_congr {f₁ f₂ : Mat k r → ℂ} (h : ∀ g ∈ GV k r, f₁ g = f₂ g) {X : Mat k r} (hX : inLie k r X)
    {g : Mat k r} (hg : g ∈ GV k r) : RdV X f₁ g = RdV X f₂ g := by sorry
