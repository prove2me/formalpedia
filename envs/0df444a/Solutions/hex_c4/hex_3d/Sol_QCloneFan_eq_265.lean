-- Prove2me | solution 1 for QCloneFan.eq_265
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:17:50.216743+00:00
-- url     : https://prove2.me/submissions/6aa2124d-af4c-4f2b-8058-0249ef3db341

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

open QCloneFan Matrix

lemma qcf265_prim (d : ℕ) (hd : d ≠ 0) : IsPrimitiveRoot (omega d) d :=
  Complex.isPrimitiveRoot_exp d hd

lemma qcf265_sum (d : ℕ) (hd : d ≠ 0) (e : ℤ) (he : ¬ (d : ℤ) ∣ e) :
    ∑ n : Fin d, (omega d ^ e) ^ (n : ℕ) = 0 := by
  have hp := qcf265_prim d hd
  have hx : omega d ^ e ≠ 1 := by
    rwa [Ne, hp.zpow_eq_one_iff_dvd]
  have hxd : (omega d ^ e) ^ d = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, hp.zpow_eq_one_iff_dvd]
    exact dvd_mul_left _ _
  rw [Fin.sum_univ_eq_sum_range (fun n => (omega d ^ e) ^ n), geom_sum_eq hx, hxd]
  simp

theorem solution (d : ℕ) (hd : 2 ≤ d) (α : Fin d → ℂ) (hα : IsUnitVec α) :
    haveI : NeZero d := ⟨by omega⟩
    let ξ := bell d 0 0
    let lhs : (Fin d × Fin d) × Fin d → ℂ := fun p => α p.1.1 * ξ (p.1.2, p.2)
    let bob : Fin d → Fin d → Fin d → ℂ := fun m n x =>
      ∑ k : Fin d, omega d ^ (-((n : ℤ) * (k : ℤ))) * α k * (if x = k + m then 1 else 0)
    let Urec : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ := fun m n =>
      Matrix.of fun i j => if j = i + m then omega d ^ ((i : ℕ) * (n : ℕ)) else 0
    lhs = (fun p => (1 / d : ℂ) * ∑ m : Fin d, ∑ n : Fin d, bell d m n p.1 * bob m n p.2) ∧
    ∀ m n : Fin d, Urec m n *ᵥ bob m n = α := by
  intro ξ lhs bob Urec
  have hd0 : d ≠ 0 := by omega
  have hω0 : omega d ≠ 0 := Complex.exp_ne_zero _
  have : NeZero d := ⟨hd0⟩
  constructor
  · funext ⟨⟨a, p⟩, b⟩
    simp only [lhs, ξ, bob, bell]
    have h1 : ∀ k m : Fin d, (b = k + m) ↔ (k = b - m) := fun k m => by
      constructor <;> intro h <;> subst h <;> simp
    have h2 : ∀ m : Fin d, (p = a + m) ↔ (m = p - a) := fun m => by
      constructor <;> intro h <;> subst h <;> simp
    simp only [h1, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ite_mul, zero_mul, add_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hsd : (Real.sqrt d : ℂ) ≠ 0 := by
      have : (0:ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hd0)
      exact_mod_cast this.ne'
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    split_ifs with hpb
    · subst hpb
      have hk : b - (b - a) = a := sub_sub_cancel b a
      simp only [hk, Fin.val_zero, mul_zero, pow_zero]
      have hterm : ∀ n : Fin d, omega d ^ ((a : ℕ) * (n : ℕ)) / (Real.sqrt d : ℂ) *
          (omega d ^ (-(((n : ℕ) : ℤ) * ((a : ℕ) : ℤ))) * α a) = α a / (Real.sqrt d : ℂ) := by
        intro n
        rw [← zpow_natCast, div_mul_eq_mul_div, ← mul_assoc, ← zpow_add₀ hω0]
        push_cast
        rw [show ((a:ℕ):ℤ) * ((n:ℕ):ℤ) + -(((n:ℕ):ℤ) * ((a:ℕ):ℤ)) = 0 by ring, zpow_zero, one_mul]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · set k := b - (p - a) with hk
      have hak : a ≠ k := by
        intro h
        apply hpb
        have h' : b = k + (p - a) := by rw [hk, sub_add_cancel]
        rw [h', ← h, add_sub_cancel]
      have hndvd : ¬ (d : ℤ) ∣ ((a : ℕ) : ℤ) - ((k : ℕ) : ℤ) := by
        rintro ⟨c, hc⟩
        have ha := a.isLt
        have hk' := k.isLt
        apply hak
        apply Fin.ext
        rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
        · have : c ≤ -1 := by omega
          nlinarith
        · subst hc0; omega
        · have : 1 ≤ c := by omega
          nlinarith
      have hterm : ∀ n : Fin d, omega d ^ ((a : ℕ) * (n : ℕ)) / (Real.sqrt d : ℂ) *
          (omega d ^ (-(((n : ℕ) : ℤ) * ((k : ℕ) : ℤ))) * α k) =
          (omega d ^ (((a : ℕ) : ℤ) - ((k : ℕ) : ℤ))) ^ (n : ℕ) * (α k / (Real.sqrt d : ℂ)) := by
        intro n
        rw [← zpow_natCast (omega d ^ _), ← _root_.zpow_mul, ← zpow_natCast (omega d),
          mul_div_assoc', div_mul_eq_mul_div, ← mul_assoc, ← zpow_add₀ hω0]
        congr 3
        push_cast
        ring
      simp only [hterm, ← Finset.sum_mul, qcf265_sum d hd0 _ hndvd, zero_mul, mul_zero]
  · intro m n
    funext i
    simp only [Urec, bob, Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, add_left_inj,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hω0]
    push_cast
    rw [show ((i:ℕ):ℤ) * ((n:ℕ):ℤ) + -(((n:ℕ):ℤ) * ((i:ℕ):ℤ)) = 0 by ring, zpow_zero, one_mul]
