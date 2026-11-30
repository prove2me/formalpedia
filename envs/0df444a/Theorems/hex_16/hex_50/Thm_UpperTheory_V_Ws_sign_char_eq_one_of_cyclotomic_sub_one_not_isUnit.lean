-- Prove2me | Theorems.hex_16.hex_50.Thm_UpperTheory_V_Ws_sign_char_eq_one_of_cyclotomic_sub_one_not_isUnit
-- name    : UpperTheory.V.Ws.sign_char_eq_one_of_cyclotomic_sub_one_not_isUnit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:09.61368+00:00
-- url     : https://prove2.me/theorems/1650f4b3-500e-511f-8629-f71aeaaeac2c
-- title:
--   Ws: sign char eq one of cyclotomic sub one not is Unit
-- statement:
--   The Ws construction uses the sign char eq one of cyclotomic sub one not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/SignCharEqOneOfCyclotomicSubOneNotIsUnit.lean#L26-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/SignCharEqOneOfCyclotomicSubOneNotIsUnit.lean#L26-L55

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_13.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_StabilizerIndexBounds_SignCharEqOneOfCyclotomicSubOneNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial Matrix UpperTheory.V

theorem UpperTheory.V.Ws.sign_char_eq_one_of_cyclotomic_sub_one_not_isUnit :
    ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      (ε : G →* ℤ_[l]ˣ), Continuous ε → ∀ η : G →* ℤˣ, IsOpen (η.ker : Set G) → ε.ker ≤ η.ker →
      ∀ g, ¬ IsUnit ((ε g : ℤ_[l]) - 1) → η g = 1 := by sorry
