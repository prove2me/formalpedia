-- Prove2me | Theorems.hex_0c.hex_15.Thm_GlobalTheory_T_newform_norm_coeff_prime_le_of_not_dvd_level
-- name    : GlobalTheory.T.newform_norm_coeff_prime_le_of_not_dvd_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:13:13.070629+00:00
-- url     : https://prove2.me/theorems/0c150c5b-6df1-5693-bcee-2cfbc779ecee
-- title:
--   T: newform norm coeff prime le of not dvd level
-- statement:
--   The T construction uses the newform norm coeff prime le of not dvd level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L304-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L304-L305

import Mathlib
import Definitions.hex_c8.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_Imports
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformNormCoeffPrimeLeOfNotDvdLevel
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.newform_norm_coeff_prime_le_of_not_dvd_level : ∀ (k : ℕ) (g : Newform k) (p : ℕ), p.Prime → ¬ p ∣ g.M → ‖g.a p‖ ≤ (p : ℝ) ^ ((k : ℝ) / 2) + (p : ℝ) ^ ((k : ℝ) / 2 - 1) := by sorry
