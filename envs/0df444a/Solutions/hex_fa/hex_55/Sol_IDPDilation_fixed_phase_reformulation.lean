-- Prove2me | solution 1 for IDPDilation.fixed_phase_reformulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:22.230843+00:00
-- url     : https://prove2.me/submissions/650e3349-46a7-4886-99c5-f0c1021115ae

import Mathlib
namespace IDPDilation.FPAux
theorem coe_cancel (a : ℝ) (x : EReal) : (a : EReal) + (((-a : ℝ) : EReal) + x) = x := by
  rw [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]
theorem coe_add_sInf (a : ℝ) (S : Set EReal) :
    (a : EReal) + sInf S = sInf ((fun t => (a : EReal) + t) '' S) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    exact add_le_add le_rfl (sInf_le ht)
  · set J := sInf ((fun t => (a : EReal) + t) '' S)
    have h1 : ((-a : ℝ) : EReal) + J ≤ sInf S := by
      apply le_sInf
      intro t ht
      have : J ≤ (a : EReal) + t := sInf_le ⟨t, ht, rfl⟩
      have := add_le_add (le_refl ((-a : ℝ) : EReal)) this
      rwa [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add] at this
    have := add_le_add (le_refl (a : EReal)) h1
    rwa [coe_cancel] at this
theorem fixed_phase_reformulation {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (C : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ) (M : ℕ) (rhat : Fin p → ℤ)
    (Y : Set (Fin p → ℤ)) (g : (Fin p → ℤ) → ℝ) (F : (Fin n → ℤ) → EReal) :
    sInf {t | ∃ (v : Fin p → ℤ) (x : Fin n → ℤ), rhat + (M : ℤ) • v ∈ Y ∧
        (fun i => ∑ j, C i j * (rhat + (M : ℤ) • v) j) + (fun i => ∑ j, A i j * x j) = b ∧
        t = (g (rhat + (M : ℤ) • v) : EReal) + F x} =
      sInf {t | ∃ v : Fin p → ℤ, rhat + (M : ℤ) • v ∈ Y ∧
        t = (g (rhat + (M : ℤ) • v) : EReal) +
          sInf {s | ∃ x : Fin n → ℤ,
            (fun i => ∑ j, A i j * x j) =
              (b - fun i => ∑ j, C i j * rhat j) + (M : ℤ) • (fun i => -∑ j, C i j * v j) ∧
            s = F x}} := by
  apply le_antisymm
  · apply le_sInf
    rintro t ⟨v, hv, rfl⟩
    rw [coe_add_sInf]
    apply le_sInf
    rintro t' ⟨s, ⟨x, hx, rfl⟩, rfl⟩
    apply sInf_le
    refine ⟨v, x, hv, ?_, rfl⟩
    funext i
    have := congrFun hx i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    have e : ∑ j, C i j * (rhat j + (M : ℤ) * v j) = ∑ j, C i j * rhat j + (M : ℤ) * ∑ j, C i j * v j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, this]; ring
  · apply le_sInf
    rintro t ⟨v, x, hv, hx, rfl⟩
    refine le_trans (sInf_le ⟨v, hv, rfl⟩) ?_
    gcongr
    apply sInf_le
    refine ⟨x, ?_, rfl⟩
    funext i
    have := congrFun hx i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    have e : ∑ j, C i j * (rhat j + (M : ℤ) * v j) = ∑ j, C i j * rhat j + (M : ℤ) * ∑ j, C i j * v j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e] at this; linarith
end IDPDilation.FPAux
theorem solution {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (C : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ) (M : ℕ) (rhat : Fin p → ℤ)
    (Y : Set (Fin p → ℤ)) (g : (Fin p → ℤ) → ℝ) (F : (Fin n → ℤ) → EReal) :
    sInf {t | ∃ (v : Fin p → ℤ) (x : Fin n → ℤ), rhat + (M : ℤ) • v ∈ Y ∧
        (fun i => ∑ j, C i j * (rhat + (M : ℤ) • v) j) + (fun i => ∑ j, A i j * x j) = b ∧
        t = (g (rhat + (M : ℤ) • v) : EReal) + F x} =
      sInf {t | ∃ v : Fin p → ℤ, rhat + (M : ℤ) • v ∈ Y ∧
        t = (g (rhat + (M : ℤ) • v) : EReal) +
          sInf {s | ∃ x : Fin n → ℤ,
            (fun i => ∑ j, A i j * x j) =
              (b - fun i => ∑ j, C i j * rhat j) + (M : ℤ) • (fun i => -∑ j, C i j * v j) ∧
            s = F x}} :=
  IDPDilation.FPAux.fixed_phase_reformulation A C b M rhat Y g F
