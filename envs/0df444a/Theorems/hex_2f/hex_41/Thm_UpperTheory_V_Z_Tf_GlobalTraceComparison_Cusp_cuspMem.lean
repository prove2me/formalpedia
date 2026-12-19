-- Prove2me | Theorems.hex_2f.hex_41.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Cusp_cuspMem
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp.cuspMem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:17:21.618351+00:00
-- url     : https://prove2.me/theorems/2f4109bd-024d-5fdc-a8cd-95542d47abf5
-- title:
--   Cusp: cusp Mem
-- statement:
--   The Cusp construction uses the cusp Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/CuspMem.lean#L108-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/CuspMem.lean#L108-L139

import Definitions.hex_32.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_CuspSupportOf
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Strong
import Definitions.hex_b8.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_CuspMem
import Theorems.hex_19.hex_15.Thm_UpperTheory_V_Cj_S_capAct
import Theorems.hex_7e.hex_0f.Thm_UpperTheory_V_Cj_S_ciBasic
import Theorems.hex_16.hex_d1.Thm_UpperTheory_V_Cj_S_ciCompl
import Theorems.hex_97.hex_bd.Thm_UpperTheory_V_Cj_S_mem_CI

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
open UpperTheory.V.Cj.S (CI mem_CI fL ciBasic ciCompl capAct locOf Pl)
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp.GeneralLocalHecke

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp.cuspMem :
    CuspMem := by sorry
