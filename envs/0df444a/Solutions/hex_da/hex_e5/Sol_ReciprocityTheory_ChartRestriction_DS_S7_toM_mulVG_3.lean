-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.S7.toM_mulVG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:04.071485+00:00
-- url     : https://prove2.me/submissions/7f7390f4-04d0-4efc-9020-091c7dc4de84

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toM; first | rfl | omega | ring | norm_num | simp_all | grind)
