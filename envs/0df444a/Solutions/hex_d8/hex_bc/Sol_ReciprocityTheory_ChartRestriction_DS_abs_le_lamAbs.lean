-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.abs_le_lamAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:17:09.827721+00:00
-- url     : https://prove2.me/submissions/d5c56cf1-e4c8-4941-a459-556aeadf3997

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
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (lam : Fin n → ℝ) (a b : Fin n) : |lam a - lam b| ≤ lamAbs lam := by
  unfold lamAbs
  exact le_ciSup_of_le (Set.finite_range (fun a => ⨆ b, |lam a - lam b|)).bddAbove a
    (le_ciSup (Set.finite_range (fun b => |lam a - lam b|)).bddAbove b)
end ReciprocityTheory.ChartRestriction.DS
