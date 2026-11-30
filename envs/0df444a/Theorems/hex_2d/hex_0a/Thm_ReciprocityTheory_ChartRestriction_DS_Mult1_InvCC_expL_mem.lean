-- Prove2me | Theorems.hex_2d.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_expL_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.expL_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:59:16.878848+00:00
-- url     : https://prove2.me/theorems/2d0ad5af-bcb3-5967-9f23-5bfcebc86cfb
-- title:
--   Inv CC: exp L mem
-- statement:
--   The Inv CC construction uses the exp L mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L269-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L269-L272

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.expL_mem {X : Mat k r} (hX : inLie k r X) (t : ℝ) {g : Mat k r} (hg : g ∈ GV k r) :
    NormedSpace.exp (-((t : ℂ) • X)) * g ∈ GV k r := by sorry
