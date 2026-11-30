-- Prove2me | Theorems.hex_20.hex_4e.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_algebraMap_int_mem_intAd
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.algebraMap_int_mem_intAd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:02.206253+00:00
-- url     : https://prove2.me/theorems/204eaaba-e704-5495-a4de-63000b5cca62
-- title:
--   Trace Integrality Alt: algebra Map int mem int Ad
-- statement:
--   The Trace Integrality Alt construction uses the algebra Map int mem int Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L140-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L140-L145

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

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.algebraMap_int_mem_intAd (c : 𝓞 F) :
    algebraMap F (Formalism.MainNotions.S.Af F) (algebraMap (𝓞 F) F c) ∈ Formalism.UG.intAd F := by sorry
