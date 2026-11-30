-- Prove2me | Theorems.hex_1e.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_slope_curveL
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.slope_curveL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:45:39.131536+00:00
-- url     : https://prove2.me/theorems/1e049ebb-2847-5a89-94d5-7cffaf5f58f8
-- title:
--   Inv CC: slope curve L
-- statement:
--   The Inv CC construction uses the slope curve L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L248-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L248-L253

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.slope_curveL {n : ℕ} (g X : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (slope (fun t : ℝ => NormedSpace.exp (-((t : ℂ) • X)) * g) 0) (𝓝[≠] 0) (𝓝 (-(X * g))) := by sorry
