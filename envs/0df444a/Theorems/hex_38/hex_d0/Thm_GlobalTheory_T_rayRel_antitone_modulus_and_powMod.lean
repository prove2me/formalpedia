-- Prove2me | Theorems.hex_38.hex_d0.Thm_GlobalTheory_T_rayRel_antitone_modulus_and_powMod
-- name    : GlobalTheory.T.rayRel_antitone_modulus_and_powMod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:40:10.500736+00:00
-- url     : https://prove2.me/theorems/38d029c7-18b6-53c7-9106-87a8d81a1a1b
-- title:
--   T: ray Rel antitone modulus and pow Mod
-- statement:
--   The T construction uses the ray Rel antitone modulus and pow Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayRelAntitoneModulusAndPowModStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayRelAntitoneModulusAndPowModStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e2.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayRelAntitoneModulusAndPowMod
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_2e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayRelAntitoneModulusAndPowModStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rayRel_antitone_modulus_and_powMod : ∀ (F : Type) [Field F] [NumberField F], (∀ 𝔣 𝔣' I J : Ideal (𝓞 F), 𝔣' ≤ 𝔣 → RayRel F 𝔣' I J → RayRel F 𝔣 I J) ∧ (∀ l n m : ℕ, n ≤ m → powMod F l m ≤ powMod F l n) := by sorry
