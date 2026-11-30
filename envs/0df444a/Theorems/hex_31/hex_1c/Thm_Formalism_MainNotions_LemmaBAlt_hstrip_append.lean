-- Prove2me | Theorems.hex_31.hex_1c.Thm_Formalism_MainNotions_LemmaBAlt_hstrip_append
-- name    : Formalism.MainNotions.LemmaBAlt.hstrip_append
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:16:15.778139+00:00
-- url     : https://prove2.me/theorems/311ce7fb-d2ac-5653-b6b4-f0c0d73968df
-- title:
--   Lemma BAlt: hstrip append
-- statement:
--   The Lemma BAlt construction uses the hstrip append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L22-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L22-L96

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.hstrip_append {r K : ℕ} [NeZero r] [NeZero K] (n1 n2 : Fin r → ℤ) (k1 k2 : Fin K → ℤ) (B : ℕ) :
    HStrip (Fin.append n1 k1) (Fin.append n2 k2) B ↔
      ∃ b' b'' : ℕ, b' + b'' = B ∧ HStrip n1 n2 b' ∧ HStrip k1 k2 b'' ∧ k2 0 ≤ n1 (lastIdx r) := by sorry
