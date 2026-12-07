-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.S7.toM_mulVG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:28.082486+00:00
-- url     : https://prove2.me/submissions/b23ed9f6-0948-47f7-a828-ead6d2487798

import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedEmbeddingToM
import Definitions.hex_34.hex_4f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_SignedIdentityColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology Metric Kronecker
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem solution {ε : Fin n → Bool} (g h : UJ ε) : toM (g * h) = toM g * toM h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
