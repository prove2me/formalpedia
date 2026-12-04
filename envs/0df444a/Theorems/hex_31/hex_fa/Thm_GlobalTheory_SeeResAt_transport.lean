-- Prove2me | Theorems.hex_31.hex_fa.Thm_GlobalTheory_SeeResAt_transport
-- name    : GlobalTheory.SeeResAt.transport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:37:28.154163+00:00
-- url     : https://prove2.me/theorems/31fa20b6-50fa-5e64-bf17-7d945f403e14
-- title:
--   See Res At: transport
-- statement:
--   The See Res At construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueLevelCharacterArgumentAtTypePlace.lean#L349-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueLevelCharacterArgumentAtTypePlace.lean#L349-L360

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_5b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesOverNormAndCoverWithConjugates
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueLevelCharacterArgumentAtTypePlace
import Theorems.hex_28.hex_b3.Thm_GlobalTheory_VolTransport_transport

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
open GlobalTheory GlobalTheory.SeeResAt
open Classical Matrix GlobalTheory.SeeConjChar

theorem GlobalTheory.SeeResAt.transport {I I' : AutInst} (h : I = I') {ρ k : ℕ}
    (P : ∀ I : AutInst, (Fin ρ → Formalism.L2.SG.HidaSetting.VA I) → (Fin ρ → Formalism.L2.SG.HidaSetting.VA I) → Formalism.L2.SG.HidaSetting.VA I →
      (Fin k → Formalism.L2.SG.HidaSetting.VA I) → (Fin k → Formalism.L2.SG.HidaSetting.VA I) → TensorProduct I.F I.E (Af I.F) → Prop)
    (e f : Fin ρ → Formalism.L2.SG.HidaSetting.VA I) (z : Formalism.L2.SG.HidaSetting.VA I) (b bd : Fin k → Formalism.L2.SG.HidaSetting.VA I)
    (ew : TensorProduct I.F I.E (Af I.F)) (hP : P I e f z b bd ew) :
    P I' (cast (congrArg (fun I : AutInst => Fin ρ → Formalism.L2.SG.HidaSetting.VA I) h) e)
      (cast (congrArg (fun I : AutInst => Fin ρ → Formalism.L2.SG.HidaSetting.VA I) h) f)
      (cast (congrArg (fun I : AutInst => Formalism.L2.SG.HidaSetting.VA I) h) z)
      (cast (congrArg (fun I : AutInst => Fin k → Formalism.L2.SG.HidaSetting.VA I) h) b)
      (cast (congrArg (fun I : AutInst => Fin k → Formalism.L2.SG.HidaSetting.VA I) h) bd)
      (cast (congrArg (fun I : AutInst => TensorProduct I.F I.E (Af I.F)) h) ew) := by sorry
