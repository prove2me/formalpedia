-- Prove2me | Theorems.hex_30.hex_ed.Thm_GlobalTheory_T_inert_prime_ne_typePrime
-- name    : GlobalTheory.T.inert_prime_ne_typePrime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:45:14.152652+00:00
-- url     : https://prove2.me/theorems/30edcc9c-a609-4e5b-a457-b057c6f134a1
-- title:
--   T: inert prime ne type Prime
-- statement:
--   The T construction uses the inert prime ne type Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPrimeNeTypePrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPrimeNeTypePrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_09.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNeTypePrime
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_9f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNeTypePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inert_prime_ne_typePrime : ∀ (D : D7) (l : ℕ) (k : Fin 2), TwistedPlaces.InertK D l → l ≠ D.host.g k := by sorry
