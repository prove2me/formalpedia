-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.JacB.exp_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:23:39.612414+00:00
-- url     : https://prove2.me/submissions/a7e93f41-a3d9-4107-b4ef-d3c9044a91f2

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA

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
open scoped InnerProductSpace Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.JacB
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.JacB
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp ((2 : ℝ) • X) = NormedSpace.exp X * NormedSpace.exp X := by
  rw [two_smul]
  first
  | exact Matrix.exp_add_of_commute _ _ (Commute.refl X)
  | exact Matrix.exp_add_of_commute (Commute.refl X)
  | exact NormedSpace.exp_add_of_commute (Commute.refl X)
end ReciprocityTheory.ChartRestriction.DS.JacB
