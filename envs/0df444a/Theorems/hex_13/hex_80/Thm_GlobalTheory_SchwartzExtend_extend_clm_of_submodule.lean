-- Prove2me | Theorems.hex_13.hex_80.Thm_GlobalTheory_SchwartzExtend_extend_clm_of_submodule
-- name    : GlobalTheory.SchwartzExtend.extend_clm_of_submodule
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:02:27.661412+00:00
-- url     : https://prove2.me/theorems/1380de8e-4ad5-43ce-8dc7-a168aef4d0d1
-- title:
--   Schwartz Extend: extend clm of submodule
-- statement:
--   The Schwartz Extend construction uses the extend clm of submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzExtensionFromSubspace.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzExtensionFromSubspace.lean#L126-L128

import Mathlib
import Definitions.hex_04.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivSchwartzCompClmLe
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchwartzExtend

theorem GlobalTheory.SchwartzExtend.extend_clm_of_submodule : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (P : Submodule ℝ Y),
    ∃ E : SchwartzMap P ℂ →L[ℂ] SchwartzMap Y ℂ, ∀ (φ : SchwartzMap P ℂ) (p : P), E φ (p : Y) = φ p := by sorry
