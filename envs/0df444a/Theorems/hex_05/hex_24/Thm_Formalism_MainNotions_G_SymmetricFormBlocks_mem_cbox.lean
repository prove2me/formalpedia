-- Prove2me | Theorems.hex_05.hex_24.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_mem_cbox
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.mem_cbox
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:05:21.250677+00:00
-- url     : https://prove2.me/theorems/0524290c-7f0f-5371-95ac-0608a046cf5c
-- title:
--   Symmetric Form Blocks: mem cbox
-- statement:
--   The Symmetric Form Blocks construction uses the mem cbox property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegmentWeightedCountingBoundOfAllRemainingBounds.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegmentWeightedCountingBoundOfAllRemainingBounds.lean#L24-L29

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_76.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_Imports
import Definitions.hex_57.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SegmentWeightedCountingBoundOfAllRemainingBounds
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.mem_cbox {dl : DCl X} {aTop : Fin X.s → ℕ} :
    aTop ∈ cbox C0 CE1 CE2 X dl ↔
      aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA) ∧ Compat C0 CE1 CE2 X dl aTop := by sorry
