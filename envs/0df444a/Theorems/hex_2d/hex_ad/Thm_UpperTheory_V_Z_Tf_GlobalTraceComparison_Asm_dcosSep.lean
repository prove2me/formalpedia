-- Prove2me | Theorems.hex_2d.hex_ad.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Asm_dcosSep
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.dcosSep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:44:32.451477+00:00
-- url     : https://prove2.me/theorems/2dad9670-9276-57e0-ac6d-1572070232ae
-- title:
--   Asm: dcos Sep
-- statement:
--   The Asm construction uses the dcos Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/DcosSep.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/DcosSep.lean#L105-L107

import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_0f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagTMemIwGL
import Definitions.hex_ab.hex_30.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DoubleCosetSeparation
import Definitions.hex_3d.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_DcosSep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e6.hex_39.Thm_UpperTheory_Reformulated_B_DoubleCosetSeparation_dcosSep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.dcosSep :
    UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.DcosSep := by sorry
