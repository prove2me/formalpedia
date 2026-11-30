-- Prove2me | Theorems.hex_27.hex_6e.Thm_GlobalTheory_T_pow_of_sUnit_localPower_at_places
-- name    : GlobalTheory.T.pow_of_sUnit_localPower_at_places
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:47:57.367936+00:00
-- url     : https://prove2.me/theorems/276ee8db-2f53-58c4-991b-c613f2c7b976
-- title:
--   T: pow of s Unit local Power at places
-- statement:
--   The T construction uses the pow of s Unit local Power at places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PowOfSUnitLocalPowerAtPlacesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PowOfSUnitLocalPowerAtPlacesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowOfSUnitLocalPowerAtPlaces
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_ca.hex_47.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowOfSUnitLocalPowerAtPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pow_of_sUnit_localPower_at_places : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] [DecidableEq (HeightOneSpectrum (𝓞 F))] (ζ : F) (S T : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → AdmP p F S → sUnits F (S ∪ T) ⊔ finPow p F T = ⊤ → ∀ y ∈ sUnits F (S ∪ T), y ∈ finPow p F S → ∃ r : F, r ^ p = (y : F) := by sorry
