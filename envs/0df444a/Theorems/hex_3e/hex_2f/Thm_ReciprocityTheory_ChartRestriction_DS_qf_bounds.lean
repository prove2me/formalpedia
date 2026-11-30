-- Prove2me | Theorems.hex_3e.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_qf_bounds
-- name    : ReciprocityTheory.ChartRestriction.DS.qf_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:28.878616+00:00
-- url     : https://prove2.me/theorems/3e2fc064-d97c-5b68-8acb-76724d7939bb
-- title:
--   DS: qf bounds
-- statement:
--   The DS construction uses the qf bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L177-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L177-L189

import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
import Definitions.hex_24.hex_af.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SCoefGeTwoOfHc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.qf_bounds {ε : Fin n → Bool} {lam : Fin n → ℝ} {h0 : ℝ} (hlam : IsHCParam lam)
    (hgap : GapAtLeast ε lam h0) (z : PCoord ε → ℂ) :
    (h0 + 1) * hs (pmat z) / 2 ≤ Qf lam z ∧ Qf lam z ≤ lamAbs lam * hs (pmat z) := by sorry
