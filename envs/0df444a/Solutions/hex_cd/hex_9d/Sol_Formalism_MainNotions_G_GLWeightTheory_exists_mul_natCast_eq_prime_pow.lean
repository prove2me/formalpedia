-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.exists_mul_natCast_eq_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:16:21.71015+00:00
-- url     : https://prove2.me/submissions/be79a365-a2ea-4437-99ef-fe9659c5a656

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_7b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DvrFractionFieldCharZeroPrime
import Theorems.hex_3c.hex_69.Thm_Formalism_MainNotions_G_GLWeightTheory_natCast_unit_of_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {p : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (S : UniformizedDVR p O) (hp : p.Prime) {N de : ℕ} (hN : N ≠ 0) (hv : N.factorization p ≤ de) :
    ∃ o : O, o * (N : O) = (p : O) ^ de := by
  obtain ⟨u, hu⟩ := natCast_unit_of_coprime S (c := N / p ^ N.factorization p)
    (Nat.Coprime.symm (Nat.coprime_ordCompl hp hN))
  refine ⟨(p : O) ^ (de - N.factorization p) * ↑u⁻¹, ?_⟩
  have hN' : (N : O) = (p : O) ^ (N.factorization p) * ((N / p ^ N.factorization p : ℕ) : O) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N p]
    rw [Nat.cast_mul, Nat.cast_pow]
  rw [hN', ← hu]
  calc (p : O) ^ (de - N.factorization p) * ↑u⁻¹ * ((p : O) ^ (N.factorization p) * ↑u)
      = (p : O) ^ (de - N.factorization p) * (p : O) ^ (N.factorization p) * (↑u⁻¹ * ↑u) := by ring
    _ = (p : O) ^ de := by rw [Units.inv_mul, mul_one, ← pow_add, Nat.sub_add_cancel hv]
end Formalism.MainNotions.G.GLWeightTheory
