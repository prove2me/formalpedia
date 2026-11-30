-- Prove2me | Theorems.hex_46.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_heisG_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_heisG_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:29:55.189221+00:00
-- url     : https://prove2.me/theorems/46e3af12-14cd-4555-a882-b5c1b6dbbe8f
-- title:
--   A: nh heis G apply
-- statement:
--   The A construction uses the nh heis G apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L41-L45

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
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
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r' : ℕ)

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_heisG_apply (v : Fin (2 * (1 + r') + k + 1) → ℂ) (b : ℂ) (p t : Fin (2 * (1 + r') + k + 1)) :
    heisG k r' v b p t = (if p = t then 1 else 0) - e0 k r' p * herm (Hpk k (1 + r')) (bvec t) v +
      (v p + b * e0 k r' p) * (if t = nhLst k r' then 1 else 0) := by sorry
