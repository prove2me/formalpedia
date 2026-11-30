-- Prove2me | Theorems.hex_2f.hex_a7.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_exists_nat_mul_IntAf
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_mul_IntAf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:09:37.374421+00:00
-- url     : https://prove2.me/theorems/2fa79595-ed66-584d-833f-351021ab06fd
-- title:
--   Trace Integrality Alt: exists nat mul Int Af
-- statement:
--   The Trace Integrality Alt construction uses the exists nat mul Int Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L102-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L102-L129

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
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

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_mul_IntAf (a : E ⊗[F] Formalism.MainNotions.S.Af F) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : E ⊗[F] Formalism.MainNotions.S.Af F) * a ∈ Formalism.MainNotions.S.IntAf F E := by sorry
