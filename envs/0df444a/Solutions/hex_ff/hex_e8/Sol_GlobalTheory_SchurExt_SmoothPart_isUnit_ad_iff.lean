-- Prove2me | solution 1 for GlobalTheory.SchurExt.SmoothPart.isUnit_ad_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:40.538764+00:00
-- url     : https://prove2.me/submissions/10bd03ea-54c9-4b83-b6ce-d22da8cfbb53

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.SchurExt.SmoothPart
theorem _root_.solution (a : Ad E) : IsUnit a ↔ IsUnit (pInf E a) ∧ IsUnit (pFin E a) := by
  change IsUnit a ↔ IsUnit ((infEq E).symm a.1) ∧ IsUnit a.2
  rw [isUnit_map_iff]
  exact Prod.isUnit_iff (x := (a : InfiniteAdeleRing E × Af E))
end GlobalTheory.SchurExt.SmoothPart
