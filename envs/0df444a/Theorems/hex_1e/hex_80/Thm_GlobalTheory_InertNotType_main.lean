-- Prove2me | Theorems.hex_1e.hex_80.Thm_GlobalTheory_InertNotType_main
-- name    : GlobalTheory.InertNotType.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:53:37.429963+00:00
-- url     : https://prove2.me/theorems/1e80c131-0db9-4872-83ef-fb213c9f4ff6
-- title:
--   Inert Not Type: main
-- statement:
--   The Inert Not Type construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPrimeNeTypePrime.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPrimeNeTypePrime.lean#L9-L26

import Mathlib
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_09.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNeTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.InertNotType

theorem GlobalTheory.InertNotType.main : ∀ (D : D7) (l : ℕ) (k : Fin 2), TwistedPlaces.InertK D l → l ≠ D.host.g k := by sorry
