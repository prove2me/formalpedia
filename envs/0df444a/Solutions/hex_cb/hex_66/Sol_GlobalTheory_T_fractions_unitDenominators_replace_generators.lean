-- Prove2me | solution 1 for GlobalTheory.T.fractions_unitDenominators_replace_generators
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:16:55.516498+00:00
-- url     : https://prove2.me/submissions/d9d5cfec-a1fc-477e-a335-2d022e3a9fbe

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Polynomial

theorem solution : ∀ (L : Type) [Field L] (ψ : ℂ →+* L) (V : ValuationSubring L) (P : L → Prop) (s₀ : Finset L), (∀ x ∈ s₀, ∃ b d : L, P b ∧ P d ∧ d ≠ 0 ∧ d⁻¹ ∈ V ∧ x = b / d) → (∀ s ∈ V, ∃ b ∈ Subring.closure (Set.range ψ ∪ ↑s₀), ∃ d ∈ Subring.closure (Set.range ψ ∪ ↑s₀), d ≠ 0 ∧ d⁻¹ ∈ V ∧ s = b / d) → ∃ t : Finset L, (∀ x ∈ t, P x) ∧ ∀ s ∈ V, ∃ b ∈ Subring.closure (Set.range ψ ∪ ↑t), ∃ d ∈ Subring.closure (Set.range ψ ∪ ↑t), d ≠ 0 ∧ d⁻¹ ∈ V ∧ s = b / d := by
  classical
  intro L _ ψ V P s₀ h1 h2
  choose! bf df hspec using h1
  let t : Finset L := s₀.image bf ∪ s₀.image df
  let Dall : L := ∏ x ∈ s₀, df x
  have htP : ∀ x ∈ t, P x := by
    intro x hx
    simp only [t, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (hspec y hy).1
    · exact (hspec y hy).2.1
  have hD0 : Dall ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x hx => (hspec x hx).2.2.1)
  have hDinv : Dall⁻¹ ∈ V := by
    rw [← Finset.prod_inv_distrib]
    exact Subring.prod_mem _ (fun x hx => (hspec x hx).2.2.2.1)
  let C : Subring L := Subring.closure (Set.range ψ ∪ ↑t)
  have hDC : Dall ∈ C := Subring.prod_mem _ (fun x hx => Subring.subset_closure
    (Or.inr (by
      simp only [t, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
      exact Or.inr ⟨x, hx, rfl⟩)))
  have key : ∀ y ∈ Subring.closure (Set.range ψ ∪ ↑s₀), ∃ N : ℕ, ∃ y' ∈ C, y = y' / Dall ^ N := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨c, rfl⟩ | hy
      · exact ⟨0, ψ c, Subring.subset_closure (Or.inl ⟨c, rfl⟩), by simp⟩
      · have hdy := (hspec y hy).2.2.1
        have hE : ∏ x ∈ s₀.erase y, df x ≠ 0 :=
          Finset.prod_ne_zero_iff.2 (fun x hx => (hspec x (Finset.mem_of_mem_erase hx)).2.2.1)
        refine ⟨1, bf y * ∏ x ∈ s₀.erase y, df x, C.mul_mem (Subring.subset_closure (Or.inr ?_)) ?_, ?_⟩
        · simp only [t, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
          exact Or.inl ⟨y, hy, rfl⟩
        · exact Subring.prod_mem _ (fun x hx => Subring.subset_closure (Or.inr (by
            simp only [t, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
            exact Or.inr ⟨x, Finset.mem_of_mem_erase hx, rfl⟩)))
        · have hDy : Dall = df y * ∏ x ∈ s₀.erase y, df x := (Finset.mul_prod_erase s₀ df hy).symm
          rw [pow_one, hDy]
          conv_lhs => rw [(hspec y hy).2.2.2.2]
          field_simp
    | zero => exact ⟨0, 0, C.zero_mem, by simp⟩
    | one => exact ⟨0, 1, C.one_mem, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨N1, y', hy', rfl⟩ := hy
      obtain ⟨N2, z', hz', rfl⟩ := hz
      refine ⟨N1 + N2, y' * Dall ^ N2 + z' * Dall ^ N1, C.add_mem (C.mul_mem hy' (C.pow_mem hDC _)) (C.mul_mem hz' (C.pow_mem hDC _)), ?_⟩
      field_simp
      ring
    | neg y _ hy =>
      obtain ⟨N1, y', hy', rfl⟩ := hy
      exact ⟨N1, -y', C.neg_mem hy', by ring⟩
    | mul y z _ _ hy hz =>
      obtain ⟨N1, y', hy', rfl⟩ := hy
      obtain ⟨N2, z', hz', rfl⟩ := hz
      exact ⟨N1 + N2, y' * z', C.mul_mem hy' hz', by rw [pow_add]; field_simp⟩
  refine ⟨t, htP, fun s hs => ?_⟩
  obtain ⟨b, hb, d, hd, hd0, hdV, rfl⟩ := h2 s hs
  obtain ⟨N1, b', hb', rfl⟩ := key b hb
  obtain ⟨N2, d', hd', rfl⟩ := key d hd
  have hd'0 : d' ≠ 0 := by
    intro h; apply hd0; rw [h]; simp
  have hDN1 : Dall ^ N1 ≠ 0 := pow_ne_zero _ hD0
  have hDN2 : Dall ^ N2 ≠ 0 := pow_ne_zero _ hD0
  refine ⟨b' * Dall ^ N2, C.mul_mem hb' (C.pow_mem hDC _), d' * Dall ^ N1,
    C.mul_mem hd' (C.pow_mem hDC _), mul_ne_zero hd'0 hDN1, ?_, ?_⟩
  · have e : (d' * Dall ^ N1)⁻¹ = (d' / Dall ^ N2)⁻¹ * (Dall⁻¹) ^ (N1 + N2) := by
      rw [pow_add, inv_pow, inv_pow]
      field_simp
    rw [e]
    exact V.toSubring.mul_mem hdV (V.toSubring.pow_mem hDinv _)
  · field_simp
