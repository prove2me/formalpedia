-- Prove2me | solution 1 for NielsenSemitaLogic.finite_group_has_propertyT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:20:35.075108+00:00
-- url     : https://prove2.me/submissions/dfcc089b-b3da-4b0f-a670-42010dbe0c09

import Mathlib
import Definitions.hex_f8.hex_6c.Def_NS_IsometricRep

open NielsenSemitaLogic

theorem solution (G : Type) [Group G] [Fintype G] :
    HasPropertyT G := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro H _ _ ρ ⟨v, hv0, hv⟩
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hsum : ∀ (g : G) (s : Finset G) (f : G → H),
      ρ.act g (∑ x ∈ s, f x) = ∑ x ∈ s, ρ.act g (f x) := by
    intro g s f
    let φ : H →+ H := ⟨⟨ρ.act g, by simpa using ρ.act_smul g 0 0⟩, ρ.act_add g⟩
    exact map_sum φ f s
  set S : H := ∑ h : G, ρ.act h v with hS
  refine ⟨(Fintype.card G : ℝ)⁻¹ • S, ?_, ?_⟩
  · intro h0
    have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hS0 : S = 0 := by
      have := smul_eq_zero.mp h0
      rcases this with h | h
      · exact absurd h (inv_ne_zero hc.ne')
      · exact h
    have hd : (Fintype.card G : ℝ) • v - S = ∑ h : G, (v - ρ.act h v) := by
      rw [Finset.sum_sub_distrib]; simp [hS, Nat.cast_smul_eq_nsmul]
    have hlt : ‖∑ h : G, (v - ρ.act h v)‖ < Fintype.card G * ‖v‖ := by
      calc _ ≤ ∑ h : G, ‖v - ρ.act h v‖ := norm_sum_le _ _
        _ < ∑ h : G, ‖v‖ := by
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro h _
          rw [norm_sub_rev]; simpa using hv h
        _ = _ := by simp
    rw [← hd, hS0, sub_zero, norm_smul, Real.norm_natCast] at hlt
    exact lt_irrefl _ hlt
  · intro g
    rw [ρ.act_smul, hS, hsum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
    intro x; simp [ρ.act_mul]
