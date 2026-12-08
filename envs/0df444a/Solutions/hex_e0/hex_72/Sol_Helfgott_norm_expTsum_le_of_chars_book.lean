-- Prove2me | solution 1 for Helfgott.norm_expTsum_le_of_chars_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T16:30:42.725682+00:00
-- url     : https://prove2.me/submissions/5dd6e7b3-e1b8-4ab0-a033-31a2e136d471

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar

open MeasureTheory Finset Complex
open scoped BigOperators

namespace Helfgott

/-! ### The additive character `e` and its relation to `fourier` -/

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, ofReal_add, mul_add, Complex.exp_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  simp [Complex.norm_exp]

theorem norm_mul_e (z : ℂ) (t : ℝ) : ‖z * e t‖ = ‖z‖ := by
  rw [norm_mul, norm_e, mul_one]

/-- `fourier n (↑t) = e (n t)`. -/
theorem fourier_coe_eq_e (n : ℤ) (t : ℝ) :
    fourier n ((t : ℝ) : AddCircle (1 : ℝ)) = e (n * t) := by
  rw [fourier_coe_apply]
  simp only [e]
  congr 1
  push_cast
  ring

/-- The real-parameter exponential sum `∑ aₙ e(nβ)`. -/
noncomputable def expTE (a : ℕ → ℂ) (β : ℝ) : ℂ := ∑' n, a n * e (n * β)

/-- The real-parameter character sum `∑ aₙ χ(n) e(nβ)`. -/
noncomputable def ScharE {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑' n, a n * χ (n : ZMod q) * e (n * β)

theorem expSum_coe (a : ℕ → ℂ) (t : ℝ) :
    expSum a ((t : ℝ) : AddCircle (1 : ℝ)) = expTE a t := by
  unfold expSum expTE
  congr 1
  ext n
  rw [fourier_coe_eq_e]
  simp only [Int.cast_natCast]

theorem Schar_coe {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ) :
    Schar χ a ((β : ℝ) : AddCircle (1 : ℝ)) = ScharE χ a β := by
  unfold Schar ScharE
  congr 1
  ext n
  rw [fourier_coe_eq_e]
  simp only [Int.cast_natCast]

/-! ### Montgomery: geometric sums -/

theorem e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have : ((t : ℂ) - n) * (2 * Real.pi * I) = 0 := by rw [sub_mul, ← hn]; ring
    have := (mul_eq_zero.1 this).resolve_right hpi
    exact_mod_cast sub_eq_zero.1 this
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

theorem e_nat_mul' (b : ℕ) (t : ℝ) : e (b * t) = e t ^ b := by
  rw [e, e, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem sum_e_range (m n : ℕ) (hm : 1 ≤ m) :
    ∑ b ∈ range m, e (b * n / m) = if m ∣ n then (m : ℂ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hterm : ∀ b : ℕ, e (b * n / m) = e (n / m) ^ b := fun b => by
    rw [← e_nat_mul']; congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have : e ((m : ℝ) * k / m) = 1 := (e_eq_one_iff _).2 ⟨k, by push_cast; field_simp⟩
    push_cast
    simp [this]
  · have hne : e (n / m) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (e_eq_one_iff _).1 h
      apply hdvd
      have : (n : ℝ) = m * k := by field_simp at hk; linarith
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hneg; push Not at hneg
        have : (k : ℝ) < 0 := by exact_mod_cast hneg
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [show (0 : ℝ) < m by positivity]
      have hz : (n : ℤ) = m * k := by exact_mod_cast this
      refine ⟨k.toNat, ?_⟩
      have : ((n : ℕ) : ℤ) = ((m * k.toNat : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hk0]; exact hz
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : e (n / m) ^ m = 1 := by
      rw [← e_nat_mul', (e_eq_one_iff _).2 ⟨n, by push_cast; field_simp⟩]
    rw [this]; simp

theorem sum_moebius_divisors (g : ℕ) (_hg : 1 ≤ g) :
    ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f g)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

/-! ### Gauss sums of induced characters -/

theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N t : ℕ) :
    ∑ c ∈ range (N * t), g c = ∑ c₀ ∈ range N, ∑ j ∈ range t, g (c₀ + N * j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show N * (t + 1) = N * t + N by ring, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [add_comm]

theorem sum_periodic_e {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) :
    ∑ c ∈ range (N * t), f c * e (c / (N * t)) =
      if t = 1 then ∑ c ∈ range N, f c * e (c / N) else 0 := by
  have hperk : ∀ b j, f (b + N * j) = f b := by
    intro b j
    induction j with
    | zero => simp
    | succ j ih => rw [show b + N * (j + 1) = (b + N * j) + N by ring, hper, ih]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  rw [sum_range_mul_split]
  have h1 : ∀ c₀ ∈ range N, ∑ j ∈ range t, f (c₀ + N * j) * e (((c₀ + N * j : ℕ) : ℝ) / (N * t)) =
      f c₀ * e (c₀ / (N * t)) * ∑ j ∈ range t, e (j * 1 / t) := by
    intro c₀ _
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hperk, mul_assoc, ← e_add]
    congr 2
    push_cast
    field_simp
  rw [sum_congr rfl h1]
  have h2 := sum_e_range t 1 ht
  simp only [Nat.cast_one] at h2
  rw [← sum_mul, h2]
  by_cases ht1 : t = 1
  · subst ht1; simp
  · rw [if_neg (by rwa [Nat.dvd_one]), if_neg ht1, mul_zero]

theorem gauss_induced {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hzero : ∀ b, ¬ Nat.Coprime b N → f b = 0) :
    ∑ b ∈ (range (N * r)).filter (fun b => Nat.Coprime b (N * r)), f b * e (b / (N * r)) =
      (ArithmeticFunction.moebius r : ℂ) * f r * ∑ c ∈ range N, f c * e (c / N) := by
  rw [sum_filter]
  have h1 : ∀ b ∈ range (N * r), (if Nat.Coprime b (N * r) then f b * e (b / (N * r)) else 0) =
      ∑ d ∈ r.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℂ) * (f b * e (b / (N * r))) else 0 := by
    intro b _
    have hg : 1 ≤ Nat.gcd r b := Nat.gcd_pos_of_pos_left _ (by omega)
    have hm := sum_moebius_divisors (Nat.gcd r b) hg
    rw [← sum_filter]
    have hfilt : r.divisors.filter (· ∣ b) = (Nat.gcd r b).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, hm]
    by_cases hbN : Nat.Coprime b N
    · by_cases hbr : Nat.gcd r b = 1
      · rw [if_pos hbr, if_pos (Nat.Coprime.mul_right hbN (Nat.coprime_comm.1 hbr)), one_mul]
      · rw [if_neg hbr, zero_mul, if_neg]
        intro h
        exact hbr (Nat.coprime_comm.1 (Nat.Coprime.coprime_mul_left_right h))
    · rw [hzero b hbN, zero_mul]; split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ d ∈ r.divisors, (∑ b ∈ range (N * r),
      if d ∣ b then (ArithmeticFunction.moebius d : ℂ) * (f b * e (b / (N * r))) else 0) =
      if d = r then (ArithmeticFunction.moebius r : ℂ) * f r * ∑ c ∈ range N, f c * e (c / N) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨t, ht⟩, _⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    rw [← sum_filter, ← mul_sum]
    have himg : (range (N * r)).filter (d ∣ ·) =
        (range (N * t)).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
      ext b
      simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hb, ⟨c, rfl⟩⟩
        refine ⟨c, ?_, rfl⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring] at hb
        exact (Nat.mul_lt_mul_left hd0).1 hb
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, dvd_mul_right _ _⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring]
        exact (Nat.mul_lt_mul_left hd0).2 hc
    rw [himg, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h3 : ∀ c ∈ range (N * t), f (d * c) * e (((d * c : ℕ) : ℝ) / (N * r)) =
        f d * (f c * e (c / (N * t))) := by
      intro c _
      rw [hmul, mul_assoc]
      congr 3
      rw [ht]; push_cast
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    rw [sum_congr rfl h3, ← mul_sum]
    have h4 := sum_periodic_e hN ht1 f hper
    rw [h4]
    by_cases htt : t = 1
    · have hdr : d = r := by rw [ht, htt, mul_one]
      subst hdr
      rw [if_pos htt, if_pos rfl]; ring
    · rw [if_neg htt, mul_zero, mul_zero, if_neg]
      intro hdr
      apply htt
      have : d * t = d * 1 := by rw [← ht, hdr, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd0 this
  rw [sum_congr rfl h2, sum_ite_eq']
  simp [Nat.mem_divisors, show r ≠ 0 by omega]

theorem sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (F : ZMod N → M) :
    ∑ x : ZMod N, F x = ∑ c ∈ range N, F (c : ZMod N) := by
  refine Finset.sum_nbij' (fun x : ZMod N => x.val) (fun c : ℕ => (c : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro c _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hc)
  · intro x _; rw [ZMod.natCast_zmod_val]

theorem stdAddChar_natCast_eq_e {N : ℕ} [NeZero N] (c : ℕ) :
    (ZMod.stdAddChar (c : ZMod N) : ℂ) = e (c / N) := by
  have h := ZMod.stdAddChar_coe (N := N) (c : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, e]
  congr 1
  push_cast
  ring

theorem gaussSum_eq_sum_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar = ∑ c ∈ range N, χ (c : ZMod N) * e (c / N) := by
  rw [gaussSum, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun c _ => ?_
  rw [stdAddChar_natCast_eq_e]

theorem norm_sq_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = N := by
  classical
  set ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  set τ := gaussSum χ ψ
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar N
  have hconj : ∀ x : ZMod N, (starRingEnd ℂ) (ψ x) = ψ (-x) := by
    intro x
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (by simp [ψ, ZMod.stdAddChar_apply, Circle.norm_coe])]
  set K : ℝ := ∑ a : ZMod N, ‖χ a‖ ^ 2
  have hK : 0 < K := by
    have : ‖χ 1‖ ^ 2 ≤ K :=
      Finset.single_le_sum (f := fun a => ‖χ a‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ _)
    rw [map_one, norm_one] at this
    linarith
  have hA1 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = K * ‖τ‖ ^ 2 := by
    simp_rw [gaussSum_mulShift_of_isPrimitive ψ hχ, norm_mul, mul_pow, ← Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← MulChar.star_apply', norm_star]
  have hA2 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = N * K := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.mul_conj', gaussSum, map_sum, map_mul, AddChar.mulShift_apply, hconj,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b : ZMod N, ∑ a : ZMod N, ∑ b' : ZMod N,
        χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
        (N : ℂ) * (χ b * (starRingEnd ℂ) (χ b)) := by
      intro b
      rw [Finset.sum_comm]
      have h2 : ∀ b' : ZMod N, ∑ a : ZMod N,
          χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
          χ b * (starRingEnd ℂ) (χ b') * ∑ a : ZMod N, ψ (a * (b - b')) := by
        intro b'
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [show a * (b - b') = a * b + -(a * b') by ring, AddChar.map_add_eq_mul]
        ring
      simp_rw [h2, AddChar.sum_mulShift _ hψ, sub_eq_zero, ZMod.card]
      simp [Finset.sum_ite_eq]
      ring
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum]
    congr 1
    simp only [K]
    push_cast
    exact Finset.sum_congr rfl fun (b : ZMod N) _ => Complex.mul_conj' _
  have := hA1.symm.trans hA2
  have hK' : K ≠ 0 := hK.ne'
  field_simp at this
  linarith

/-! ### Bombieri's identity -/

theorem changeLevel_apply_natCast {d q : ℕ} [NeZero q] (h : d ∣ q) (χ : DirichletCharacter ℂ d)
    (b : ℕ) :
    DirichletCharacter.changeLevel h χ (b : ZMod q) = if Nat.Coprime b q then χ (b : ZMod d) else 0 := by
  split_ifs with hb
  · have := DirichletCharacter.changeLevel_eq_cast_of_dvd χ h (ZMod.unitOfCoprime b hb)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h] at this
    exact this
  · apply MulChar.map_nonunit
    rwa [ZMod.isUnit_iff_coprime]

theorem sum_char_mul_S {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    ∑ b : ZMod q, ψ b * expTE a (b.val / q + β) =
      gaussSum ψ ZMod.stdAddChar * ScharE ψ⁻¹ a β := by
  have hsum : ∀ b : ZMod q, Summable fun n : ℕ => ψ b * (a n * e (n * (b.val / q + β))) := by
    intro b
    have h1 : Summable fun n : ℕ => ‖a n * e (n * (b.val / q + β))‖ := by
      refine ha.congr fun n => ?_
      rw [norm_mul_e]
    exact (Summable.of_norm h1).mul_left (ψ b)
  have e1 : ∀ b : ZMod q, ψ b * expTE a (b.val / q + β) =
      ∑' n : ℕ, ψ b * (a n * e (n * (b.val / q + β))) := fun b => by
    rw [expTE, tsum_mul_left]
  rw [Finset.sum_congr rfl fun b _ => e1 b, ← Summable.tsum_finsetSum fun b _ => hsum b, ScharE,
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases han : a n = 0
  · simp [han]
  have hu : IsUnit (n : ZMod q) := (ZMod.unitOfCoprime n (hcop n han)).isUnit
  have hterm : ∀ b : ZMod q, ψ b * (a n * e (n * (b.val / q + β))) =
      a n * e (n * β) * (ψ b * ZMod.stdAddChar ((n : ZMod q) * b)) := by
    intro b
    have h2 : ((n : ZMod q) * b) = ((n * b.val : ℕ) : ZMod q) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [h2, stdAddChar_natCast_eq_e, mul_add, e_add]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum]
  have hg : ∑ b : ZMod q, ψ b * ZMod.stdAddChar ((n : ZMod q) * b) =
      gaussSum ψ (ZMod.stdAddChar.mulShift (hu.unit : ZMod q)) := by
    rw [gaussSum, IsUnit.unit_spec]
    rfl
  rw [hg, gaussSum_mulShift_eq ψ ZMod.stdAddChar hu.unit, IsUnit.unit_spec]
  ring

theorem norm_sq_gaussSum {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 =
      if Squarefree (q / ψ.conductor) ∧ Nat.Coprime (q / ψ.conductor) ψ.conductor
      then (ψ.conductor : ℝ) else 0 := by
  set c := ψ.conductor with hc
  have hc0 : c ≠ 0 := DirichletCharacter.conductor_ne_zero ψ
  have : NeZero c := ⟨hc0⟩
  have hcq : c ∣ q := DirichletCharacter.conductor_dvd_level ψ
  set χ := ψ.primitiveCharacter
  have hψ : DirichletCharacter.changeLevel hcq χ = ψ := DirichletCharacter.changeLevel_primitiveCharacter ψ
  set r := q / c with hr
  have hqr : q = c * r := (Nat.mul_div_cancel' hcq).symm
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, mul_zero] at hqr; exact NeZero.ne q hqr)
  set f : ℕ → ℂ := fun b => χ (b : ZMod c)
  have hτ : gaussSum ψ ZMod.stdAddChar = (ArithmeticFunction.moebius r : ℂ) * f r * gaussSum χ ZMod.stdAddChar := by
    rw [gaussSum_eq_sum_range, gaussSum_eq_sum_range]
    have h1 : ∑ b ∈ range q, ψ (b : ZMod q) * e (b / q) =
        ∑ b ∈ (range (c * r)).filter (fun b => Nat.Coprime b (c * r)), f b * e (b / (c * r)) := by
      have hqR : (c : ℝ) * r = q := by rw [hqr]; push_cast; ring
      rw [sum_filter, ← hqr, hqR]
      refine sum_congr rfl fun b _ => ?_
      rw [← hψ, changeLevel_apply_natCast]
      split_ifs <;> simp [f]
    rw [h1, gauss_induced (Nat.pos_of_ne_zero hc0) hr1 f]
    · intro b; simp [f]
    · intro a b; simp [f, map_mul]
    · intro b hb; simp only [f]
      apply MulChar.map_nonunit; rwa [ZMod.isUnit_iff_coprime]
  rw [hτ, norm_mul, norm_mul, mul_pow, mul_pow,
    norm_sq_gaussSum_of_isPrimitive (DirichletCharacter.primitiveCharacter_isPrimitive ψ)]
  have hμ : ‖(ArithmeticFunction.moebius r : ℂ)‖ ^ 2 = if Squarefree r then 1 else 0 := by
    split_ifs with hs
    · have := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
      rw [Complex.norm_intCast, ← Int.cast_abs, this]; norm_num
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
  have hχ : ‖f r‖ ^ 2 = if Nat.Coprime r c then 1 else 0 := by
    split_ifs with hcop
    · have := DirichletCharacter.unit_norm_eq_one χ (ZMod.unitOfCoprime r hcop)
      rw [ZMod.coe_unitOfCoprime] at this
      simp only [f, this, one_pow]
    · simp only [f]
      rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]; simp
  rw [hμ, hχ]
  split_ifs <;> simp_all

/-! ### The character expansion and the major-arc bound -/

theorem norm_coprimePart_le (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ‖coprimePart q c n‖ ≤ ‖c n‖ := by
  unfold coprimePart; split_ifs <;> simp

theorem summable_Schar {d : ℕ} (χ : DirichletCharacter ℂ d) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (β : ℝ) :
    Summable fun n : ℕ => a n * χ (n : ZMod d) * e (n * β) := by
  refine Summable.of_norm (ha.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_)
  rw [norm_mul, norm_mul, norm_e, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

theorem Schar_sub {d : ℕ} (χ : DirichletCharacter ℂ d) {a b : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) (β : ℝ) :
    ScharE χ (a - b) β = ScharE χ a β - ScharE χ b β := by
  unfold ScharE
  rw [← (summable_Schar χ ha β).tsum_sub (summable_Schar χ hb β)]
  congr 1; ext n; simp only [Pi.sub_apply]; ring

theorem norm_Schar_le {d : ℕ} (χ : DirichletCharacter ℂ d) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (β : ℝ) : ‖ScharE χ a β‖ ≤ ∑' n, ‖a n‖ := by
  have hle : ∀ n : ℕ, ‖a n * χ (n : ZMod d) * e (n * β)‖ ≤ ‖a n‖ := fun n => by
    rw [norm_mul, norm_mul, norm_e, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
  have hs : Summable fun n : ℕ => ‖a n * χ (n : ZMod d) * e (n * β)‖ :=
    ha.of_nonneg_of_le (fun n => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hle hs ha)

theorem Schar_primitive {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (c : ℕ → ℂ) (β : ℝ) :
    ScharE ψ (coprimePart q c) β = ScharE ψ.primitiveCharacter (coprimePart q c) β := by
  unfold ScharE
  congr 1; ext n
  have h := changeLevel_apply_natCast (DirichletCharacter.conductor_dvd_level ψ)
    ψ.primitiveCharacter n
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  rw [h]
  unfold coprimePart
  split_ifs <;> simp

theorem totient_mul_norm_le {q : ℕ} [NeZero q] {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ)
    {b : ZMod q} (hb : IsUnit b) :
    q.totient * ‖expTE a ((b.val : ℝ) / q + β)‖ ≤
      ∑ ψ : DirichletCharacter ℂ q, ‖gaussSum ψ ZMod.stdAddChar‖ * ‖ScharE ψ⁻¹ a β‖ := by
  have hid : ∑ ψ : DirichletCharacter ℂ q, ψ b⁻¹ * (gaussSum ψ ZMod.stdAddChar * ScharE ψ⁻¹ a β) =
      (q.totient : ℂ) * expTE a ((b.val : ℝ) / q + β) := by
    simp_rw [← sum_char_mul_S _ ha hcop β, mul_sum]
    rw [sum_comm]
    have : ∀ c : ZMod q, ∑ ψ : DirichletCharacter ℂ q, ψ b⁻¹ * (ψ c * expTE a (c.val / q + β)) =
        if b = c then (q.totient : ℂ) * expTE a (c.val / q + β) else 0 := by
      intro c
      simp_rw [← mul_assoc, ← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb c]
      split_ifs <;> simp
    rw [sum_congr rfl fun c _ => this c, sum_ite_eq]
    simp
  have h1 : ‖(q.totient : ℂ) * expTE a ((b.val : ℝ) / q + β)‖ =
      q.totient * ‖expTE a ((b.val : ℝ) / q + β)‖ := by
    rw [norm_mul, Complex.norm_natCast]
  rw [← h1, ← hid]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ψ _ => ?_)
  rw [norm_mul, norm_mul]
  have : ‖ψ b⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
  calc ‖ψ b⁻¹‖ * (‖gaussSum ψ ZMod.stdAddChar‖ * ‖ScharE ψ⁻¹ a β‖)
      ≤ 1 * (‖gaussSum ψ ZMod.stdAddChar‖ * ‖ScharE ψ⁻¹ a β‖) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := one_mul _

theorem norm_expTsum_e {q : ℕ} [NeZero q] {c : ℕ → ℂ}
    (hc : Summable fun n => ‖c n‖) (β : ℝ) {b : ZMod q} (hb : IsUnit b) {M : ℂ} {E D : ℝ}
    (hD : ∑' n, ‖c n - coprimePart q c n‖ ≤ D)
    (hchar : ∀ ψ : DirichletCharacter ℂ q,
      ‖ScharE ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ ≤ E) :
    ‖expTE c ((b.val : ℝ) / q + β)‖ ≤ D + ‖M‖ / q.totient + √q * (E + D) := by
  classical
  set a := coprimePart q c with ha_def
  have ha : Summable fun n => ‖a n‖ :=
    hc.of_nonneg_of_le (fun n => norm_nonneg _) (norm_coprimePart_le q c)
  have hca : Summable fun n => ‖c n - a n‖ := (hc.add ha).of_nonneg_of_le (fun n => norm_nonneg _)
    fun n => norm_sub_le _ _
  have hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q := fun n hn => by
    by_contra h; exact hn (by simp [ha_def, coprimePart, h])
  have hD0 : 0 ≤ D := (tsum_nonneg fun n => norm_nonneg _).trans hD
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hchar 1)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsplit : expTE c ((b.val : ℝ) / q + β) =
      expTE a ((b.val : ℝ) / q + β) + expTE (c - a) ((b.val : ℝ) / q + β) := by
    unfold expTE
    have s1 : Summable fun n : ℕ => a n * e (n * ((b.val : ℝ) / q + β)) :=
      Summable.of_norm (ha.congr fun n => by rw [norm_mul_e])
    have s2 : Summable fun n : ℕ => (c - a) n * e (n * ((b.val : ℝ) / q + β)) :=
      Summable.of_norm (hca.congr fun n => by rw [norm_mul_e]; rfl)
    rw [← s1.tsum_add s2]
    congr 1; ext n; simp only [Pi.sub_apply]; ring
  have hrest : ‖expTE (c - a) ((b.val : ℝ) / q + β)‖ ≤ D := by
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact hca.congr fun n => by rw [norm_mul_e]; rfl
    · refine le_trans (le_of_eq ?_) hD
      congr 1; ext n; rw [norm_mul_e]; rfl
  have hmain := totient_mul_norm_le ha hcop β hb
  have hψ : ∀ ψ : DirichletCharacter ℂ q, ‖ScharE ψ⁻¹ a β‖ ≤ (if ψ = 1 then ‖M‖ else 0) + E + D := by
    intro ψ
    rw [ha_def, Schar_primitive, ← ha_def]
    have h1 : ScharE ψ⁻¹.primitiveCharacter a β =
        ScharE ψ⁻¹.primitiveCharacter c β - ScharE ψ⁻¹.primitiveCharacter (c - a) β := by
      rw [Schar_sub _ hc ha]; ring
    rw [h1]
    have h2 := norm_Schar_le ψ⁻¹.primitiveCharacter hca β
    have h3 := hchar ψ
    have h4 : ‖(if ψ = 1 then M else 0)‖ ≤ if ψ = 1 then ‖M‖ else 0 := by
      split_ifs <;> simp
    calc ‖ScharE ψ⁻¹.primitiveCharacter c β - ScharE ψ⁻¹.primitiveCharacter (c - a) β‖
        ≤ ‖ScharE ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ +
          ‖(if ψ = 1 then M else 0)‖ + ‖ScharE ψ⁻¹.primitiveCharacter (c - a) β‖ := by
          have := norm_sub_le (ScharE ψ⁻¹.primitiveCharacter c β) (ScharE ψ⁻¹.primitiveCharacter (c - a) β)
          have := norm_le_norm_sub_add (ScharE ψ⁻¹.primitiveCharacter c β) (if ψ = 1 then M else 0)
          linarith
      _ ≤ E + (if ψ = 1 then ‖M‖ else 0) + D := by
          gcongr
          exact h2.trans hD
      _ = _ := by ring
  have hτ : ∀ ψ : DirichletCharacter ℂ q, ‖gaussSum ψ ZMod.stdAddChar‖ ≤ √q := by
    intro ψ
    have h := norm_sq_gaussSum ψ
    rw [← Real.sqrt_sq (norm_nonneg (gaussSum ψ ZMod.stdAddChar)), h]
    have hle : ψ.conductor ≤ q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (DirichletCharacter.conductor_dvd_level ψ)
    split_ifs
    · exact Real.sqrt_le_sqrt (by exact_mod_cast hle)
    · exact Real.sqrt_le_sqrt (by positivity)
  have hτ1 : ‖gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar‖ ≤ 1 := by
    have h := norm_sq_gaussSum (1 : DirichletCharacter ℂ q)
    rw [DirichletCharacter.conductor_one] at h
    have : ‖gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar‖ ^ 2 ≤ 1 := by
      rw [h]; split_ifs <;> norm_num
    nlinarith [norm_nonneg (gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar)]
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hsum : ∑ ψ : DirichletCharacter ℂ q, ‖gaussSum ψ ZMod.stdAddChar‖ * ‖ScharE ψ⁻¹ a β‖ ≤
      ‖M‖ + q.totient * (√q * (E + D)) := by
    calc ∑ ψ : DirichletCharacter ℂ q, ‖gaussSum ψ ZMod.stdAddChar‖ * ‖ScharE ψ⁻¹ a β‖
        ≤ ∑ ψ : DirichletCharacter ℂ q, ((if ψ = 1 then ‖M‖ else 0) + √q * (E + D)) := by
          refine sum_le_sum fun ψ _ => ?_
          have h1 := hψ ψ
          by_cases h : ψ = 1
          · subst h
            simp only [ite_true] at h1 ⊢
            have h2 : ‖gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar‖ * ‖M‖ ≤ ‖M‖ :=
              mul_le_of_le_one_left (norm_nonneg M) hτ1
            have h3 : ‖gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar‖ * (E + D) ≤ √q * (E + D) :=
              mul_le_mul_of_nonneg_right (hτ 1) (by positivity)
            nlinarith [norm_nonneg (gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar)]
          · simp only [h, ite_false, zero_add] at h1 ⊢
            exact mul_le_mul (hτ ψ) h1 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖M‖ + q.totient * (√q * (E + D)) := by
          rw [sum_add_distrib, sum_ite_eq' univ (1 : DirichletCharacter ℂ q), sum_const, hcard]
          simp
  have hcop_bound : ‖expTE a ((b.val : ℝ) / q + β)‖ ≤ ‖M‖ / q.totient + √q * (E + D) := by
    have := hmain.trans hsum
    rw [div_add' _ _ _ hφ.ne', le_div_iff₀ hφ]
    nlinarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith

end Helfgott

open Helfgott in
/-- **Character-sum major-arc bound (AddCircle form).** -/
theorem solution {q : ℕ} [NeZero q] {c : ℕ → ℂ}
    (hc : Summable fun n => ‖c n‖) (β : ℝ) {b : ZMod q} (hb : IsUnit b) {M : ℂ} {E D : ℝ}
    (hD : ∑' n, ‖c n - coprimePart q c n‖ ≤ D)
    (hchar : ∀ ψ : DirichletCharacter ℂ q,
      ‖Schar ψ⁻¹.primitiveCharacter c ((β : ℝ) : AddCircle (1 : ℝ)) - (if ψ = 1 then M else 0)‖ ≤ E) :
    ‖expSum c (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ))‖ ≤
      D + ‖M‖ / q.totient + Real.sqrt q * (E + D) := by
  have hchar' : ∀ ψ : DirichletCharacter ℂ q,
      ‖ScharE ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ ≤ E := by
    intro ψ
    rw [← Schar_coe]
    exact hchar ψ
  rw [expSum_coe]
  exact norm_expTsum_e hc β hb hD hchar'
