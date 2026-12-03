-- Prove2me | solution 1 for GlobalTheory.T.tateTwistCohomology_spec_twist_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:57:40.782586+00:00
-- url     : https://prove2.me/submissions/128ffa14-88b8-4ac6-91c5-69480aa0051f

import Mathlib
import Definitions.hex_bc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologySpecTwistIndependent
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologySpecTwistIndependentStatement
import Theorems.hex_af.hex_ec.Thm_GlobalTheory_EtC_untwist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], IsUnit (q : A) → (∃ ζ : A, Polynomial.aeval ζ (Polynomial.cyclotomic q ℤ) = 0) → ∀ n i j : ℤ, Nonempty (Ht q (sp A) n i ≃+ Ht q (sp A) n j) := by
  first | (exact @GlobalTheory.EtC.untwist) | (exact GlobalTheory.EtC.untwist) | (intros; apply GlobalTheory.EtC.untwist  <;> assumption)
end _root_.GlobalTheory.T
