-- Prove2me | Theorems.hex_44.hex_6e.Thm_Formalism_MainNotions_UnusedSlot80_CrA_adapted
-- name    : Formalism.MainNotions.UnusedSlot80.CrA.adapted
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:38:46.2685+00:00
-- url     : https://prove2.me/theorems/446e8541-ee4c-4bd8-a64a-8ca482027487
-- title:
--   Cr A: adapted
-- statement:
--   The Cr A construction uses the adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StageStep.lean#L72-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StageStep.lean#L72-L140

import Mathlib
import Definitions.hex_3f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_StageStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrA
variable {K : Type*} [Field K] {d : ℕ}

theorem Formalism.MainNotions.UnusedSlot80.CrA.adapted (G : ℤ → Submodule K (Fin d → K)) (hG : Antitone G) (lo hi : ℤ) (hlh : lo ≤ hi)
    (hlo : G lo = ⊤) :
    ∃ (I : ℕ) (P : Fin I → Fin d → K) (Q : Fin I → Fin d → K) (h : Fin I → ℤ),
      (∀ c : Fin d → K, c = ∑ i, (∑ m, Q i m * c m) • P i) ∧
      (∀ i, P i ∈ G (h i)) ∧ (∀ i, lo ≤ h i ∧ h i ≤ hi) ∧
      ∀ u : ℤ, u ≤ hi → ∀ c ∈ G u, ∀ i, h i < u → ∑ m, Q i m * c m = 0 := by sorry
