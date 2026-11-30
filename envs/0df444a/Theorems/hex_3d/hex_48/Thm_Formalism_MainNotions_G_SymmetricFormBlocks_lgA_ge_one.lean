-- Prove2me | Theorems.hex_3d.hex_48.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_lgA_ge_one
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.lgA_ge_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:09.337323+00:00
-- url     : https://prove2.me/theorems/3d4897af-2128-5435-8771-a403a01c59ef
-- title:
--   Symmetric Form Blocks: lg A ge one
-- statement:
--   The Symmetric Form Blocks construction uses the lg A ge one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMHypOf.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestTMHypOf.lean#L27-L34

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.lgA_ge_one (p a r : ℕ) (hp : 1 < p) (hr : 1 ≤ r) : 1 ≤ lgA p a r := by sorry
