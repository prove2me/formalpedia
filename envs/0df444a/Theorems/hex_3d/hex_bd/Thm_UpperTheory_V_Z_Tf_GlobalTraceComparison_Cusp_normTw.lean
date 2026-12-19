-- Prove2me | Theorems.hex_3d.hex_bd.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Cusp_normTw
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp.normTw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:25:06.446482+00:00
-- url     : https://prove2.me/theorems/3dbd5f5e-2c28-524e-a5a4-96b8089db3f6
-- title:
--   Cusp: norm Tw
-- statement:
--   The Cusp construction uses the norm Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/NormTw.lean#L115-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/NormTw.lean#L115-L160

import Definitions.hex_32.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_CuspSupportOf
import Definitions.hex_7a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieCentralElementTraceStatement
import Definitions.hex_df.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceOperatorEigenvalueSumStatement
import Definitions.hex_62.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralEigenExponentialStatement
import Definitions.hex_7c.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AuxiliaryCuspLemmaStatement
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTwistBound
import Definitions.hex_87.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacter
import Definitions.hex_a7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTwA
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStringStepB
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_64.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_NormTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp
open GlobalTheory.Mem.Chr.CharModel

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp.normTw :
    NormTw := by sorry
