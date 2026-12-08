-- Prove2me | solution 3 for PositivityTheory.RgHe3.CasimirBoundOperators.bOp_apply_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:03:21.903534+00:00
-- url     : https://prove2.me/submissions/a4a1b238-b52f-4398-9d67-9c04e0a90a5a

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirBoundOperators
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
theorem solution (Ω : Module.End ℂ M) (κ R : ℝ) (x : M) :
    bOp Ω κ R x = x + ((R ^ 2)⁻¹ : ℝ) • uOp Ω κ (uOp Ω κ x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold uOp; first | rfl | ring | abel | norm_num | simp_all | grind)
