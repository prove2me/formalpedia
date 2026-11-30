-- Prove2me | Theorems.hex_31.hex_39.Thm_UpperTheory_V_Chr_abLevel
-- name    : UpperTheory.V.Chr.abLevel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:29:03.081622+00:00
-- url     : https://prove2.me/theorems/3139813f-0c0e-4732-a136-c60d24264c7b
-- title:
--   Chr: ab Level
-- statement:
--   The Chr construction uses the ab Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/AbLevel.lean#L49-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/AbLevel.lean#L49-L82

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_c7.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevChange
import Definitions.hex_42.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_AbLevel
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr

theorem UpperTheory.V.Chr.abLevel :
    (∀ (A : AbF) (E : Type) [Field E] [NumberField E], IsAbField A E → HasLevel E A.m A.H) ∧
          ∀ (A : AbF) (e q d : ℕ) (E : Type) [Field E] [NumberField E], IsCompField A e q d E → ∀ (N : ℕ) [NeZero N], 2 ^ (e + 2) ∣ N → A.m ∣ N → q ∣ N → d ∣ N →
            ∃ H : Subgroup (ZMod N)ˣ, HasLevel E N H ∧ ∀ (u : (ZMod N)ˣ) (a : ℕ), (u : ZMod N) = (a : ZMod N) →
              (u ∈ H ↔ (a ≡ 1 [MOD 2 ^ (e + 2)] ∨ a + 1 ≡ 0 [MOD 2 ^ (e + 2)]) ∧ A.ker a ∧ jacobiSym (a : ℤ) q = 1 ∧ jacobiSym (a : ℤ) d = 1) := by sorry
