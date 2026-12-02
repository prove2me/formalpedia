-- Prove2me | Theorems.hex_28.hex_28.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_inl_ne
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.inl_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:20:32.238716+00:00
-- url     : https://prove2.me/theorems/282834f6-a213-5e36-b682-efdfe7dcadb5
-- title:
--   Symmetric Form Blocks: inl ne
-- statement:
--   The Symmetric Form Blocks construction uses the inl ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CommCondition.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CommCondition.lean#L7-L13

import Definitions.hex_e3.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv
import Definitions.hex_19.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommCondition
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.inl_ne {N r t : ℕ} (a b : ℕ) (ha : a < N) (hb : b < N) (hab : a ≠ b) (c c' : Fin r) :
    (Sum.inl (Formalism.GM.M.finPos N a, c) : Formalism.GM.M.BVar N r t) ≠ Sum.inl (Formalism.GM.M.finPos N b, c') := by sorry
