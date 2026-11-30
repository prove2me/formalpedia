-- Prove2me | Theorems.hex_01.hex_f0.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_p_ne_two
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.p_ne_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:53:22.305835+00:00
-- url     : https://prove2.me/theorems/01f0e9c0-8657-5445-bb65-d1ee42c53486
-- title:
--   Symmetric Form Blocks: p ne two
-- statement:
--   The Symmetric Form Blocks construction uses the p ne two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMHypOf.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMHypOf.lean#L42-L45

import Definitions.hex_3b.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExponentMatrixFirstDepthEq
import Definitions.hex_02.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMHypOf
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
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.p_ne_two {CYb Cde Ck CD Cb Cc : ℝ} (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) : X.p ≠ 2 := by sorry
