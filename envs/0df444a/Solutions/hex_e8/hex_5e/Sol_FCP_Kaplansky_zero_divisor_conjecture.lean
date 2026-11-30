-- Prove2me | solution 1 for FCP.Kaplansky.zero_divisor_conjecture
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-11-30T08:51:05.192714+00:00
-- url     : https://prove2.me/submissions/7e1191d4-31cc-4c64-afaf-b88978c5be9c

import Definitions.hex_25.hex_f1.Def_KaplanskyZeroDivisorWitness

/-! Kaplansky's zero-divisor conjecture fails for `K = 𝔽₂` and the witness group
`OAIKaplansky.Witness.G`: it is torsion-free, and `α * β = 0` with `α, β ≠ 0`. -/

namespace FCP.Kaplansky.WitnessDisproof

open OAIKaplansky OAIKaplansky.Witness

/-- The facts `exists_torsionFree_zero_divisors` asserts of the chosen witnesses. -/
theorem witness_spec :
    Group.IsFinitelyPresented G ∧ (∀ g : G, IsOfFinOrder g → g = 1) ∧
      α ≠ 0 ∧ β ≠ 0 ∧ α * β = 0 := by
  have h := Classical.choose_spec (Classical.choose_spec exists_torsionFree_zero_divisors)
  have hab := Classical.choose_spec (Classical.choose_spec h.2.2)
  exact ⟨h.1, h.2.1, hab⟩

end FCP.Kaplansky.WitnessDisproof

theorem solution : ¬ (∀ (K : Type) [Field K] (G : Type) [Group G]
    (_hG : ∀ g : G, IsOfFinOrder g → g = 1), NoZeroDivisors (MonoidAlgebra K G)) := by
  intro h
  obtain ⟨-, htf, hα, hβ, hαβ⟩ := FCP.Kaplansky.WitnessDisproof.witness_spec
  have := h (ZMod 2) OAIKaplansky.Witness.G htf
  rcases mul_eq_zero.mp hαβ with h0 | h0
  · exact hα h0
  · exact hβ h0
