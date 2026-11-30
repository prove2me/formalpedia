-- Prove2me | Theorems.hex_30.hex_4d.Thm_GlobalTheory_T_divisibility_of_vanishing_powers
-- name    : GlobalTheory.T.divisibility_of_vanishing_powers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:27:10.375341+00:00
-- url     : https://prove2.me/theorems/304d5ea3-7cbd-5418-8dc7-7d96876d8765
-- title:
--   T: divisibility of vanishing powers
-- statement:
--   The T construction uses the divisibility of vanishing powers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisibilityOfVanishingPowersStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisibilityOfVanishingPowersStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ff.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityOfVanishingPowers
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_12.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityOfVanishingPowersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.divisibility_of_vanishing_powers : ∀ (R C ι : Type) [CommRing R] [Field C] (f : ι → (R →+* C)) (ξ : R), ξ ∈ nonZeroDivisors R → (∀ i, f i ξ = 0) → (∀ r : R, (∀ i, f i r = 0) → ξ ∣ r) → ∀ (n : ℕ) (r : R), (∀ i, ∃ s : R, f i s ≠ 0 ∧ ξ ^ n ∣ s * r) → ξ ^ n ∣ r := by sorry
