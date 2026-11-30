-- Prove2me | Theorems.hex_3c.hex_39.Thm_GlobalTheory_T_relativeHeight_entry_le_adelicHeightGL
-- name    : GlobalTheory.T.relativeHeight_entry_le_adelicHeightGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:49:04.531809+00:00
-- url     : https://prove2.me/theorems/3c392f08-41c9-5dda-a2b4-2f21e5291d43
-- title:
--   T: relative Height entry le adelic Height GL
-- statement:
--   The T construction uses the relative Height entry le adelic Height GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeHeightEntryLeAdelicHeightGLStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeHeightEntryLeAdelicHeightGLStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeHeightEntryLeAdelicHeightGL
import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeHeightEntryLeAdelicHeightGLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relativeHeight_entry_le_adelicHeightGL : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (γ : GL (Fin N) E) (i j : Fin N), GlobalTheory.RatCount.htE F ((γ : Matrix (Fin N) (Fin N) E) i j) ≤ GlobalTheory.AdelicU.heightGL F (Formalism.UG.bc (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (F := F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F)) γ) := by sorry
