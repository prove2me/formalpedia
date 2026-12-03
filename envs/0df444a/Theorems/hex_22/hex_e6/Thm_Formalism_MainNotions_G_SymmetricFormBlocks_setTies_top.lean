-- Prove2me | Theorems.hex_22.hex_e6.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_setTies_top
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.setTies_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:19:30.19449+00:00
-- url     : https://prove2.me/theorems/22e62d64-7cd8-5a00-9345-7cfa4005e4d3
-- title:
--   Symmetric Form Blocks: set Ties top
-- statement:
--   The Symmetric Form Blocks construction uses the set Ties top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMSizeOf.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMSizeOf.lean#L43-L56

import Definitions.hex_9f.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_WindowEntryLeTwoMulA
import Definitions.hex_84.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMSizeOf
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
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.setTies_top {dl : DCl X} {a : Fin X.s → ℕ} (ha : a ∈ cbox C0 CE1 CE2 X dl)
    {x : Σ _ : SegBlock X.s X.r, Lv C0 CE1 CE2 X} (hx : x ∈ idx C0 CE1 CE2 X dl a) :
    (XMof C0 CE1 CE2 X dl a x.1 x.2).LL.setTies (XMof C0 CE1 CE2 X dl a x.1 x.2).T
        (XMof C0 CE1 CE2 X dl a x.1 x.2).top = lLL C0 CE1 CE2 X (aTopPt C0 CE1 CE2 X dl a) x.1 x.2 := by sorry
