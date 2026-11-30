-- Prove2me | Theorems.hex_2f.hex_0c.Thm_GlobalTheory_DeRham_localisation_of_liftSemi_bijective
-- name    : GlobalTheory.DeRham.localisation_of_liftSemi_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:45:32.809659+00:00
-- url     : https://prove2.me/theorems/2f0c00fa-7a04-4a7b-865f-a0ee766d7229
-- title:
--   De Rham: localisation of lift Semi bijective
-- statement:
--   The De Rham construction uses the localisation of lift Semi bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearLiftBijectiveLocalization.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearLiftBijectiveLocalization.lean#L7-L30

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_1d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearLiftBijectiveLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DeRham TensorProduct
open GlobalTheory

theorem GlobalTheory.DeRham.localisation_of_liftSemi_bijective :
    ∀ {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (f : R) [IsLocalization.Away f R']
      {M M' : Type 1} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
      (ρ : M →ₛₗ[algebraMap R R'] M'), Function.Bijective (GlobalTheory.DeRham.liftSemi ρ) →
      (∀ m' : M', ∃ (n : ℕ) (x : M), algebraMap R R' f ^ n • m' = ρ x) ∧
        ∀ x : M, ρ x = 0 → ∃ n : ℕ, f ^ n • x = 0 := by sorry
