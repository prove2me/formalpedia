-- Prove2me | Theorems.hex_12.hex_0b.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexa_trace_inclR__338eee6defdc
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ldexa_trace_inclR__338eee6defdc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:42:57.815037+00:00
-- url     : https://prove2.me/theorems/120b03c1-b026-51df-b1be-b09707e4c962
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ldexa trace incl R  338eee6defdc: P2 M Positivity Theory Siegel Weil Formula Ldexa trace incl R  338eee6defdc
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ldexa trace incl R  338eee6defdc construction uses the P2 M Positivity Theory Siegel Weil Formula Ldexa trace incl R  338eee6defdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L67-L70

import Definitions.hex_c4.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SDarb
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_24.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_AdelicCoordinatesEvalZeroFormMemAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexa
open PositivityTheory.SiegelWeilFormula.Ald
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option linter.unusedSectionVars false

theorem P2M_PositivityTheory_SiegelWeilFormula_Ldexa_trace_inclR__338eee6defdc [FiniteDimensional F E] (e : E) :
    Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) e) = algebraMap F (AF F) (Algebra.trace F E e) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ldexa».«trace_inclR'» := P2M_PositivityTheory_SiegelWeilFormula_Ldexa_trace_inclR__338eee6defdc
