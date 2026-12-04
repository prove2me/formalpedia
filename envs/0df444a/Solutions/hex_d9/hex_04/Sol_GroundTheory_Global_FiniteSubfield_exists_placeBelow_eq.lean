-- Prove2me | solution 1 for GroundTheory.Global.FiniteSubfield.exists_placeBelow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:16.270507+00:00
-- url     : https://prove2.me/submissions/638df1a2-cfb8-40af-b6dc-be53a88b945c

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.FiniteSubfield
variable (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] (hP : P ≠ ⊥)
variable {P}
variable (P)
namespace GroundTheory.Global.FiniteSubfield
theorem _root_.solution (K : FiniteSubfield) (v : HeightOneSpectrum (𝓞 K.1)) :
    ∃ (P : Ideal (𝓞 ℚ̄)) (_ : P.IsPrime) (hP : P ≠ ⊥), placeBelow P hP K = v := by
  have hinj : Function.Injective (algebraMap (𝓞 K.1) (𝓞 ℚ̄)) := fun a b hab ↦
    RingOfIntegers.ext (Subtype.ext (congrArg (fun z : 𝓞 ℚ̄ ↦ (z : ℚ̄)) hab))
  obtain ⟨Q, -, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 ℚ̄) v.asIdeal ⊥
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQv, Ideal.comap_bot_of_injective _ hinj]
  exact ⟨Q, hQ, hQ0, HeightOneSpectrum.ext hQv⟩
end GroundTheory.Global.FiniteSubfield
