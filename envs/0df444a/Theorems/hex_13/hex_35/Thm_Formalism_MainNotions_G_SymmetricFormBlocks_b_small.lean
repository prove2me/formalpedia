-- Prove2me | Theorems.hex_13.hex_35.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_b_small
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.b_small
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:15:42.203374+00:00
-- url     : https://prove2.me/theorems/1335fb88-8782-5e47-a856-6a94e2b75d9b
-- title:
--   Symmetric Form Blocks: b small
-- statement:
--   The Symmetric Form Blocks construction uses the b small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/WindowEntryLeTwoMulA.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/WindowEntryLeTwoMulA.lean#L27-L31

import Definitions.hex_04.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SegDistsLtG
import Definitions.hex_9f.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_WindowEntryLeTwoMulA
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
variable (hS : SegFacts C0 CE1 CE2 X)
include hS

theorem Formalism.MainNotions.G.SymmetricFormBlocks.b_small : 5 / 2 * X.L.b' ≤ X.L.a / 8 := by sorry
