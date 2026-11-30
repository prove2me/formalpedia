-- Prove2me | Theorems.hex_2e.hex_61.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_mem_OE_of_inclE_mem
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.mem_OE_of_inclE_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:50:27.576152+00:00
-- url     : https://prove2.me/theorems/2e6126c5-dcc1-4a6c-8d4f-c323bb6baf18
-- title:
--   Trace Integrality Alt: mem OE of incl E mem
-- statement:
--   The Trace Integrality Alt construction uses the mem OE of incl E mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L189-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L189-L226

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.mem_OE_of_inclE_mem (e : E) (he : Formalism.UG.inclE (F := F) (Formalism.MainNotions.S.Af F) e ∈ Formalism.MainNotions.S.IntAf F E) :
    e ∈ (algebraMap (𝓞 E) E).range := by sorry
