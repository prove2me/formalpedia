-- Prove2me | solution 1 for GlobalTheory.LcvSub.fcoord_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:03:11.333052+00:00
-- url     : https://prove2.me/submissions/3760f3f1-bdda-4efc-9f13-05992b6a0ae7

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_1c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PosDefExistsFrame
import Definitions.hex_b1.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EmbGramDetConjugate
import Definitions.hex_33.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecInjectiveMapOfLinearIndependent
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegLogLeLcvOfIntegralForm
import Definitions.hex_d4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegRankMulLogLeLogCovolumeHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.LcvSub
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.LcvSub
theorem _root_.solution {d : ℕ} (X : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ) (v : InfinitePlace K)
    (x : Fin d → K) :
    Formalism.HermitianLatticesTheory.fcoord (Pi.basisFun K (Fin d)) X v x = (X v)⁻¹ *ᵥ (fun i => v.embedding (x i)) := by
  unfold Formalism.HermitianLatticesTheory.fcoord
  congr 1
end GlobalTheory.LcvSub
