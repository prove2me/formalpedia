-- Prove2me | solution 1 for GlobalTheory.CoefPsi.conj_mem_VV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:12.625772+00:00
-- url     : https://prove2.me/submissions/665852c4-feb9-4c93-8b2a-025f74705da5

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_c9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeadingMinorsWeightVectorEqTensorExtremalVectors
import Definitions.hex_a2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
import Definitions.hex_37.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFockSSelf
import Theorems.hex_98.hex_fa.Thm_Formalism_L2_Ker_map_mem_VV
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_44.hex_c0.Thm_GlobalTheory_Proof_TensorMapDescent_map_mem_VV
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped Matrix
open GlobalTheory GlobalTheory.CoefPsi
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CoefPsi
theorem _root_.solution (n : ℕ) (lam' : ι → DomWeight n) {F : Formalism.L2.DIV.Pol ℂ ι n}
    (hF : F ∈ Formalism.L2.DIV.VV ℂ lam') : map (starRingEnd ℂ) F ∈ Formalism.L2.DIV.VV ℂ lam' := by
  exact GlobalTheory.Proof.TensorMapDescent.map_mem_VV (starRingEnd ℂ) lam' F hF
end GlobalTheory.CoefPsi
