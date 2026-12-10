-- Prove2me | solution 1 for GlobalTheory.ArcBaseFactor.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T09:46:30.728561+00:00
-- url     : https://prove2.me/submissions/47b169c4-96b3-4ff1-9118-16d3c113c7b5

import Mathlib
set_option autoImplicit false
theorem solution (p : ℕ) (hp : p.Prime) : ∃ W : ValuationSubring ℂ, (p : ℂ) ∈ W.nonunits := by
  let A : Subring ℂ := (Int.castRingHom ℂ).range
  have hpA : (p : ℂ) ∈ A := ⟨(p : ℤ), by simp⟩
  let a : A := ⟨(p : ℂ), hpA⟩
  have hne : Ideal.span {a} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨⟨u, hu⟩, hu1⟩ := h.exists_right_inv
    obtain ⟨m, rfl⟩ := hu
    have h1 : ((p : ℤ) * m : ℤ) = 1 := by
      have : (p : ℂ) * (m : ℂ) = 1 := congrArg Subtype.val hu1
      exact_mod_cast this
    have : (p : ℤ) ∣ 1 := ⟨m, h1.symm⟩
    have h2 : p ∣ 1 := by exact_mod_cast this
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  obtain ⟨V, -, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {a}) hne
  exact ⟨V, hV ⟨a, Ideal.subset_span rfl, rfl⟩⟩
