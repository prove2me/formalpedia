-- Prove2me | Theorems.hex_38.hex_7b.Thm_GlobalTheory_NL_Coker_le_satM
-- name    : GlobalTheory.NL.Coker.le_satM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:34:04.628332+00:00
-- url     : https://prove2.me/theorems/387b5578-7cc6-4635-9ebb-a8e33ca655b0
-- title:
--   Coker: le sat M
-- statement:
--   The Coker construction uses the le sat M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSatMOfSmul.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSatMOfSmul.lean#L32-L33

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Coker
open Formalism.BasicNotions
variable {O : Type} [CommRing O] {n : ℕ} {M : Type} [AddCommGroup M] [Module (LetA O n) M]

theorem GlobalTheory.NL.Coker.le_satM (p : ℕ) {P N : Submodule (LetA O n) M} (h : P ≤ N) : P ≤ satM p P N := by sorry
