-- Prove2me | solution 1 for GlobalTheory.EvalNormTransfer.iotaX_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:04:56.226489+00:00
-- url     : https://prove2.me/submissions/bf89fe29-1cd9-4d8b-a1f4-4e37632cad77

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsLevelSubPrincipalLevelHilbertModelStatement
import Definitions.hex_0d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslatedRowEvaluationSquareIntegrableNorm
import Theorems.hex_87.hex_06.Thm_GlobalTheory_EvalNormTransfer_castGA_mem_GFset
import Theorems.hex_99.hex_87.Thm_Formalism_IndefR_RationalEmbedding_iota_rat
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EvalNormTransfer
namespace GlobalTheory.EvalNormTransfer
theorem _root_.solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D)
    (g : GA D (D.sp.Y 0)) : g ∈ GQ (D.sp.Y 0) ↔ (iotaX X h).toMulEquiv g ∈ X.B.I.GFset := by
  rw [Formalism.IndefR.RationalEmbedding.iota_rat D g]
  exact (castGA_mem_GFset h.symm _).symm
end GlobalTheory.EvalNormTransfer
