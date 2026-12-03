-- Prove2me | Theorems.hex_26.hex_3a.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_Lf_lower
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.Lf_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:09:37.239136+00:00
-- url     : https://prove2.me/theorems/263ab1fb-0d78-5040-9722-f7fd9a4ffe0a
-- title:
--   Trace Integrality Alt: Lf lower
-- statement:
--   The Trace Integrality Alt construction uses the Lf lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L311-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L311-L329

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
variable (I : Formalism.MainNotions.S.AutInst)

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.Lf_lower : ∃ d : ℕ, 1 ≤ d ∧ ∀ y : Fin I.n → I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F,
    (∀ i, y i ∈ Formalism.MainNotions.S.IntAf I.F I.E) → (d : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) • y ∈ I.Lf := by sorry
