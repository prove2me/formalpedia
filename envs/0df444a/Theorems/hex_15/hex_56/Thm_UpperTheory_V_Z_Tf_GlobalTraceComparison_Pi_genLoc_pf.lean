-- Prove2me | Theorems.hex_15.hex_56.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Pi_genLoc_pf
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.genLoc_pf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:17:10.785795+00:00
-- url     : https://prove2.me/theorems/15563a8c-c7b1-587e-a2cf-9e8536dbfe7c
-- title:
--   Pi: gen Loc pf
-- statement:
--   The Pi construction uses the gen Loc pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PGenLoc.lean#L333-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PGenLoc.lean#L333-L375

import Definitions.hex_83.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_SlotBasic
import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_99.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PGenLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi UpperTheory.Zero.ConvolutionTheory.EB PositivityTheory.Rg.BcB.Desc
open NumberField IsDedekindDomain Matrix Filter GlobalTheory.BCT GlobalTheory.LFun GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep
open scoped Classical
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.two_block_test_function_reduce

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.genLoc_pf :
    SlotBasic → LevTop → PfHecke → ProdOp → GenLoc := by sorry
