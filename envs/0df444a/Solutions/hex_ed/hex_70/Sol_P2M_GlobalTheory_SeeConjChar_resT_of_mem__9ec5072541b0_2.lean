-- Prove2me | solution 2 for P2M_GlobalTheory_SeeConjChar_resT_of_mem__9ec5072541b0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:58:44.098295+00:00
-- url     : https://prove2.me/submissions/a9b055e2-04b3-4f2b-aad4-767b00d4be8d

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_74.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemDeeperLevelIffReductionsSymmetricUnipotentStatement
import Definitions.hex_6b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairTable
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_d9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueOtherInstanceFormFrameStabilizerMulVec
import Theorems.hex_75.hex_19.Thm_GlobalTheory_SeeConjChar_AtConj_resT_of_mem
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
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.SeeConjChar
open Classical
theorem _root_.solution {D : D7} (PP : Pl D.host.E) (x : EAf D) (hx : x ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) :
    resT PP x = Formalism.L2.DIV.resS D.host.F PP ⟨x, hx⟩ := by
  first
  | exact (GlobalTheory.SeeConjChar.AtConj.resT_of_mem PP hx)
  | (intros; exact (GlobalTheory.SeeConjChar.AtConj.resT_of_mem PP hx))
  | (apply GlobalTheory.SeeConjChar.AtConj.resT_of_mem <;> first | assumption | infer_instance)
