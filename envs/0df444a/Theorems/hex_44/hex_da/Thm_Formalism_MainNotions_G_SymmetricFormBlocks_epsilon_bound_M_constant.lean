-- Prove2me | Theorems.hex_44.hex_da.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_epsilon_bound_M_constant
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.epsilon_bound_M_constant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:27:45.186151+00:00
-- url     : https://prove2.me/theorems/44da55fc-96d4-5397-88a4-e43a6f62f8b5
-- title:
--   Symmetric Form Blocks: epsilon bound M constant
-- statement:
--   The Symmetric Form Blocks construction uses the epsilon bound M constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/EpsilonBoundMConstant.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/EpsilonBoundMConstant.lean#L33-L38

import Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExistsHigh
import Definitions.hex_2d.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_EpsilonBoundMConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction

theorem Formalism.MainNotions.G.SymmetricFormBlocks.epsilon_bound_M_constant (Sr Yr Y κ lg CM : ℝ) (hCM : 1 ≤ CM) (hY : 1 ≤ Y) (hYr : 0 < Yr) (hS0 : 0 ≤ Sr) (hSY : Sr / Yr ≤ 7 / Y)
    (hκ : 0 < κ) (hlg : 0 ≤ lg) (hlk : 24 * lg ≤ κ) :
    2 * Sr / Yr + (2 * κ + 2 * Sr * lg / Yr) / (Y * κ) ≤ (30 + CM) / Y := by sorry
