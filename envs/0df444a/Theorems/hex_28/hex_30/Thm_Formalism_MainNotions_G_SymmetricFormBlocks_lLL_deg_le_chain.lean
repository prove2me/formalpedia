-- Prove2me | Theorems.hex_28.hex_30.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_lLL_deg_le_chain
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.lLL_deg_le_chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:15:26.650293+00:00
-- url     : https://prove2.me/theorems/2830daac-8ce3-5b00-977e-212521f86eb6
-- title:
--   Symmetric Form Blocks: l LL deg le chain
-- statement:
--   The Symmetric Form Blocks construction uses the l LL deg le chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/WindowEntryLeTwoMulA.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/WindowEntryLeTwoMulA.lean#L130-L132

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.lLL_deg_le_chain (a : Fin X.s → ℕ) (b : SegBlock X.s X.r) (x : Lv C0 CE1 CE2 X) (q : Fin (2 * X.s + 1)) :
    (lLL C0 CE1 CE2 X a b x).deg q ≤ (segChain X.p (X.S C0 CE1 CE2) a b).deg q := by sorry
