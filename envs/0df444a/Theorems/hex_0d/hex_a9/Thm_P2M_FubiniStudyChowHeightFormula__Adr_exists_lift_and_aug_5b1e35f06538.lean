-- Prove2me | Theorems.hex_0d.hex_a9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_and_aug_5b1e35f06538
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_and_aug_5b1e35f06538
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:09.205137+00:00
-- url     : https://prove2.me/theorems/0da9eba2-1f47-5dd8-8895-8f565a379cfc
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists lift and aug 5b1e35f06538: P2 M Fubini Study Chow Height Formula  Adr exists lift and aug 5b1e35f06538
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists lift and aug 5b1e35f06538 construction uses the P2 M Fubini Study Chow Height Formula  Adr exists lift and aug 5b1e35f06538 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsLiftAndAug.lean#L33-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsLiftAndAug.lean#L33-L77

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_7e.hex_51.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsLiftAndAug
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
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_and_aug_5b1e35f06538 : ∀ (B : Type) [CommRing B] (Q : PDPoly B),
    (∀ (C : Type) [CommRing C] (f : B →+* C) (c : ℕ → C), c 0 = 1 →
      (∀ m n, c m * c n = ((m + n).choose m : C) * c (m + n)) →
      ∃ F : Q.P →+* C, (∀ b, F (algebraMap B Q.P b) = f b) ∧ ∀ n, F (Q.e n) = c n) ∧
    ∃ ε : Q.P →ₐ[B] B, ∀ p, p ∈ Q.aug ↔ ε p = 0 := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_lift_and_aug» := P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_and_aug_5b1e35f06538
