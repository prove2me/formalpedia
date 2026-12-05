-- Prove2me | Theorems.hex_11.hex_06.Thm_GlobalTheory_T_gram_invariant_pow_le_haar_weight
-- name    : GlobalTheory.T.gram_invariant_pow_le_haar_weight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:30:20.638991+00:00
-- url     : https://prove2.me/theorems/1106212b-d929-5a42-bcab-ec21e32d34ce
-- title:
--   T: gram invariant pow le haar weight
-- statement:
--   The T construction uses the gram invariant pow le haar weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeightStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeightStatement.lean#L6-L7

import Mathlib
import Definitions.hex_41.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramInvariantPowLeHaarWeight
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_1b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramInvariantPowLeHaarWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gram_invariant_pow_le_haar_weight : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (r k TT : ℕ) (rd H : ℝ) (γ : PN.Pts E r), 0 < rd → (∀ a, 1 ≤ ∏ v : InfinitePlace E, (rd ^ (2 * (endIdx γ a * (2 * r + 1 - endIdx γ a))))⁻¹ * v (endMin γ a) ^ 2) → NDPt rd γ ≤ H → NGPt rd TT γ ^ (k - 1) ≤ H ^ (6 * (2 * r + 2)) * nPt rd k TT γ := by sorry
