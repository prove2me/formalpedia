-- Prove2me | Theorems.hex_04.hex_2d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_hypTie_proved
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.hypTie_proved
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:42.331332+00:00
-- url     : https://prove2.me/theorems/042d5703-469f-5b8a-a5ec-65e3efaf551f
-- title:
--   Symmetric Form Blocks: hyp Tie proved
-- statement:
--   The Symmetric Form Blocks construction uses the hyp Tie proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockValuationZpOfValuationBound.lean#L79-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockValuationZpOfValuationBound.lean#L79-L180

import Definitions.hex_8c.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegSubSingle
import Definitions.hex_98.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfValuationBound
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
open MvPolynomial Finset Formalism.GM Formalism.GM.M
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.hypTie_proved (hB : G.BlockOK) : Formalism.InvariantFactorPaths.KP.LL.HypJoin p (r := r) G := by sorry
