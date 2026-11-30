-- Prove2me | solution 1 for GlobalTheory.NormSum.IntSt.norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:07:42.064387+00:00
-- url     : https://prove2.me/submissions/d2b3c37a-fab0-4411-b699-a64bb41e3337

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_cf.hex_93.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_IntegralLeaf_LeafINTFree
import Definitions.hex_34.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_ArchimedeanLeaf_LeafARCHFree
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPairSpherical
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsPairPoint
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open GlobalTheory GlobalTheory.NormSum
namespace GlobalTheory.NormSum
namespace IntSt
theorem _root_.solution (h : IntSt) : IntNormSt := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun D δ t0 Q _ _ hQ K _ _ _ σ ι N B L P P' zA zA' hN hB h1 hL hs hc hn => ?_⟩
  obtain ⟨S, del, -, -, h3⟩ := h D Q N B L hQ hN hB h1 hL
  let : StarRing K := starRingOfComm
  exact ⟨_, h3 δ t0 K σ ι P P' zA zA' hs hc hn⟩
end IntSt
end GlobalTheory.NormSum
