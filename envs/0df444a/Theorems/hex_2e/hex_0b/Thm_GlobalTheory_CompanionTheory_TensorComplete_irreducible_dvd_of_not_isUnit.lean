-- Prove2me | Theorems.hex_2e.hex_0b.Thm_GlobalTheory_CompanionTheory_TensorComplete_irreducible_dvd_of_not_isUnit
-- name    : GlobalTheory.CompanionTheory.TensorComplete.irreducible_dvd_of_not_isUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:06.770193+00:00
-- url     : https://prove2.me/theorems/2e0b09a0-10be-4e91-a5a7-4a296e400c42
-- title:
--   Tensor Complete: irreducible dvd of not is Unit
-- statement:
--   The Tensor Complete construction uses the irreducible dvd of not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L137-L141

import Mathlib
import Definitions.hex_00.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfPowSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorComplete
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]

theorem GlobalTheory.CompanionTheory.TensorComplete.irreducible_dvd_of_not_isUnit {q r : R} (hq : Irreducible q) (hr : ¬IsUnit r) : q ∣ r := by sorry
