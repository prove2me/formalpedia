-- Prove2me | solution 1 for QEC.Coding.BDL26RXFiniteBlockTransport.coarse_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T16:49:05.637008+00:00
-- url     : https://prove2.me/submissions/2c4c2aff-9c44-4b0a-8a16-bfe8c2c6a603

import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Theorems.hex_b8.hex_2e.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_lower_supported
import Theorems.hex_f0.hex_5a.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_lower_syndrome
import Theorems.hex_95.hex_a7.Thm_QEC_Coding_BDL26RXQBlockTransport_lower_supported
import Theorems.hex_d6.hex_67.Thm_QEC_Coding_BDL26RXQBlockTransport_lower_syndrome
import Theorems.hex_55.hex_a0.Thm_QEC_Coding_BDL26RXXStarTransport_lower_supported
import Theorems.hex_bf.hex_ad.Thm_QEC_Coding_BDL26RXXStarTransport_lower_syndrome
import Theorems.hex_f7.hex_7f.Thm_QEC_Coding_BDL26RXXStarTransport_zero_off_support
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXFiniteBlockTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)
namespace QEC.Coding.BDL26RXFiniteBlockTransport
theorem _root_.solution (X0 : Finset (XCoord S i)) (Q0 : Finset (QCoord S i))
    (a b : Upper S depth i) (he : Localized S depth i h X0 Q0 a b) (z : ZCoord S i) :
    (coarseSum S depth i h a b).val z =
      ∑ q ∈ neighbors S depth i X0 Q0, L S depth i h X0 a b q *
        (if (state S i.val).presentation.qz q z=true then 1 else 0) := by
  rw [← lower_syndrome S depth i h X0 Q0 a b he,indexedFamily_coboundary1]
  change (∑ q, L S depth i h X0 a b q *
    (if (state S i.val).presentation.qz q z=true then 1 else 0)) = _
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro q _ hq
  rw [zero_off_support _ _ (lower_supported S depth i h X0 Q0 a b he) q hq,zero_mul]
end QEC.Coding.BDL26RXFiniteBlockTransport
