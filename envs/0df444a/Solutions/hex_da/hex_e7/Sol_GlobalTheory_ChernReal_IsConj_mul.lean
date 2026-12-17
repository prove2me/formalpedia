-- Prove2me | solution 1 for GlobalTheory.ChernReal.IsConj.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:22:15.0361+00:00
-- url     : https://prove2.me/submissions/64bc8d40-6fbe-4f3d-adab-928b44d1e342

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyIsHomogeneous
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormsFrameIndependentClosedStatement
import Definitions.hex_d3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernRealClosed
import Theorems.hex_aa.hex_f6.Thm_GlobalTheory_ChernReal_repr_bas_mul
import Theorems.hex_52.hex_9a.Thm_GlobalTheory_ChernReal_repr_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a9.hex_75.Thm_GlobalTheory_CxForm_FormMul_repr_mul
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernReal
open Matrix Filter Topology MvPolynomial
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ComplexConjugate ComplexOrder
variable {n : ℕ}
namespace GlobalTheory.ChernReal
namespace IsConj
theorem _root_.solution {α β α' β' : Alt n} (h : IsConj α β) (h' : IsConj α' β') : IsConj (α * α') (β * β') := fun U => by
  rw [repr_mul, repr_mul, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  obtain ⟨m, e, -⟩ := repr_bas_mul S T U
  rw [e, h S, h' T, map_mul, map_mul, map_intCast]
end IsConj
end GlobalTheory.ChernReal
