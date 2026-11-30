-- Prove2me | Theorems.hex_2c.hex_2b.Thm_P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre__31b6f6759614
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre__31b6f6759614
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:05.33993+00:00
-- url     : https://prove2.me/theorems/2c2b6c50-b15e-5c5b-8c68-3b852b91ca09
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr dp of pre  31b6f6759614: P2 M Fubini Study Chow Height Formula  Adr dp of pre  31b6f6759614
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr dp of pre  31b6f6759614 construction uses the P2 M Fubini Study Chow Height Formula  Adr dp of pre  31b6f6759614 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L123-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L123-L154

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_19.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr

theorem P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre__31b6f6759614 : ∀ (B : Type) [CommRing B] (J : Ideal B) (γ : ℕ → B → B) (s : Set B), IsPreDP J γ → J = Ideal.span s → (∀ x ∈ s, ∀ m n : ℕ, n ≠ 0 → γ m (γ n x) = (m.uniformBell n : B) * γ (m * n) x) → ∃ δ : DividedPowers J, δ.dpow = γ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«dp_of_pre'» := P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre__31b6f6759614
