-- Prove2me | Theorems.hex_10.hex_27.Thm_Formalism_MainNotions_Pk_kernel_ratio_closed_of_class
-- name    : Formalism.MainNotions.Pk.kernel_ratio_closed_of_class
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:37:45.31485+00:00
-- url     : https://prove2.me/theorems/10276197-da3b-5a51-b60e-abda0c0b27b8
-- title:
--   Pk: kernel ratio closed of class
-- statement:
--   The Pk construction uses the kernel ratio closed of class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/KernelRatioClosedWithCharacters.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/KernelRatioClosedWithCharacters.lean#L8-L10

import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_70.hex_89.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_KernelRatioClosedWithCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions

theorem Formalism.MainNotions.Pk.kernel_ratio_closed_of_class {𝒞 : FamClass} (h : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → LLKerE Fm) :
    Closed 𝒞 fun Fm _ => flipTwoThree.admF7 Fm := by sorry
