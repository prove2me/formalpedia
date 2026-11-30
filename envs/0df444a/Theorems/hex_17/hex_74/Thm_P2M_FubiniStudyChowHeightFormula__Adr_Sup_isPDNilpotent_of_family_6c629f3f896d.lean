-- Prove2me | Theorems.hex_17.hex_74.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_isPDNilpotent_of_family_6c629f3f896d
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Sup_isPDNilpotent_of_family_6c629f3f896d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:00.554057+00:00
-- url     : https://prove2.me/theorems/1774075b-3268-5c31-b3bf-e25ad61afe94
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Sup is PDNilpotent of family 6c629f3f896d: P2 M Fubini Study Chow Height Formula  Adr Sup is PDNilpotent of family 6c629f3f896d
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Sup is PDNilpotent of family 6c629f3f896d construction uses the P2 M Fubini Study Chow Height Formula  Adr Sup is PDNilpotent of family 6c629f3f896d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L35-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L35-L70

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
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
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {I : Ideal R} {J J' : Ideal B} {L : Ideal C}

theorem P2M_FubiniStudyChowHeightFormula__Adr_Sup_isPDNilpotent_of_family_6c629f3f896d (δ : DividedPowers J) (s : Set B) (hs : J = Ideal.span s) (F : ℕ → Ideal B)
    (h0 : (1 : B) ∈ F 0) (hm : ∀ m n, F m * F n ≤ F (m + n)) (hg : ∀ x ∈ s, ∀ n, δ.dpow n x ∈ F n)
    (N : ℕ) (hN : ∀ n, N ≤ n → F n = ⊥) : IsNilDP δ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Sup».«isPDNilpotent_of_family» := P2M_FubiniStudyChowHeightFormula__Adr_Sup_isPDNilpotent_of_family_6c629f3f896d
