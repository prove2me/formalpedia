-- Prove2me | solution 1 for GlobalTheory.T.semilinear_lift_bijective_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:43.295534+00:00
-- url     : https://prove2.me/submissions/1ab53ab6-7466-4c73-8cc0-adffd92b09a1

import Mathlib
import Definitions.hex_1d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearLiftBijectiveLocalization
import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_d5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearLiftBijectiveLocalizationStatement
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_DeRham_localisation_of_liftSemi_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DeRham
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (f : R) [IsLocalization.Away f R'] {M M' : Type 1} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] (ρ : M →ₛₗ[algebraMap R R'] M'), Function.Bijective (GlobalTheory.DeRham.liftSemi ρ) → (∀ m' : M', ∃ (n : ℕ) (x : M), algebraMap R R' f ^ n • m' = ρ x) ∧ ∀ x : M, ρ x = 0 → ∃ n : ℕ, f ^ n • x = 0 := by
  first | exact @GlobalTheory.DeRham.localisation_of_liftSemi_bijective | exact GlobalTheory.DeRham.localisation_of_liftSemi_bijective | (intros; apply GlobalTheory.DeRham.localisation_of_liftSemi_bijective <;> assumption)
end _root_.GlobalTheory.T
