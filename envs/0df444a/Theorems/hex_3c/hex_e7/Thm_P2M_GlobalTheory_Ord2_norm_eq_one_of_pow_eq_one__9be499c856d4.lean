-- Prove2me | Theorems.hex_3c.hex_e7.Thm_P2M_GlobalTheory_Ord2_norm_eq_one_of_pow_eq_one__9be499c856d4
-- name    : P2M_GlobalTheory_Ord2_norm_eq_one_of_pow_eq_one__9be499c856d4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:06:30.608294+00:00
-- url     : https://prove2.me/theorems/3ce7ceed-bb99-5fcd-8d07-5468c06405f8
-- title:
--   P2 M Global Theory Ord2 norm eq one of pow eq one  9be499c856d4: P2 M Global Theory Ord2 norm eq one of pow eq one  9be499c856d4
-- statement:
--   The P2 M Global Theory Ord2 norm eq one of pow eq one  9be499c856d4 construction uses the P2 M Global Theory Ord2 norm eq one of pow eq one  9be499c856d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformUnitRootNotRootOfUnityOddWeight.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformUnitRootNotRootOfUnityOddWeight.lean#L11-L14

import Mathlib
import Definitions.hex_c8.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_Imports
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformNormCoeffPrimeLeOfNotDvdLevel
import Definitions.hex_46.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformUnitRootNotRootOfUnityOddWeight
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
open GlobalTheory GlobalTheory.Ord2

theorem P2M_GlobalTheory_Ord2_norm_eq_one_of_pow_eq_one__9be499c856d4 {R : Type} [NormedDivisionRing R] {z : R} {n : ℕ} (hn : 0 < n)
    (h : z ^ n = 1) : ‖z‖ = 1 := by sorry

alias «GlobalTheory».«Ord2».«norm_eq_one_of_pow_eq_one'» := P2M_GlobalTheory_Ord2_norm_eq_one_of_pow_eq_one__9be499c856d4
