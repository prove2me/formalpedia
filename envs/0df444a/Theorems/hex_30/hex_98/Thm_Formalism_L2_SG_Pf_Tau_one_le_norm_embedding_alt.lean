-- Prove2me | Theorems.hex_30.hex_98.Thm_Formalism_L2_SG_Pf_Tau_one_le_norm_embedding_alt
-- name    : Formalism.L2.SG.Pf.Tau.one_le_norm_embedding_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:43:46.330032+00:00
-- url     : https://prove2.me/theorems/30987495-6a91-547f-a0e8-d1ddf37f64ab
-- title:
--   Tau: one le norm embedding alt
-- statement:
--   The Tau construction uses the one le norm embedding alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/LatticeVectorsBoundedBelow.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/LatticeVectorsBoundedBelow.lean#L14-L46

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_22.hex_8f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfFinitelyGenerated
import Definitions.hex_29.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_LatticeVectorsBoundedBelow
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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S

theorem Formalism.L2.SG.Pf.Tau.one_le_norm_embedding_alt (I : AutInst) (a : 𝓞 I.E) (ha : a ≠ 0) :
    ∃ v, 1 ≤ ‖I.φ v (a : I.E)‖ := by sorry
