-- Prove2me | solution 1 for PvsNP.cartier_finite_field_quotient_keeps_numerator_box
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:22:56.53151+00:00
-- url     : https://prove2.me/submissions/7bd50b46-b3ae-464c-8493-33fd2157fd67

import Mathlib

set_option autoImplicit false

namespace PvsNP.CartierLinearSweep

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- Select a vector residue class of exponent coordinates, then divide the
selected exponent offsets by the common radix. -/
noncomputable def cartier (q : ℕ) (d : σ →₀ ℕ) (P : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  fun k => coeff (q • k + d) P

@[simp] theorem coeff_cartier (q : ℕ) (d k : σ →₀ ℕ) (P : MvPowerSeries σ R) :
    coeff k (cartier q d P) = coeff (q • k + d) P := rfl

/-- Simultaneous residue extraction commutes with a second factor whose
exponents are all stretched by the radix. -/
theorem cartier_expand_mul (q : ℕ) (hq : q ≠ 0) (d : σ →₀ ℕ) (bounded : ∀ i, d i < q)
    (F G : MvPowerSeries σ R) :
    cartier q d (F * expand q hq G) = cartier q d F * G := by
  classical
  ext k
  rw [coeff_cartier, coeff_mul, coeff_mul]
  let emb : ((σ →₀ ℕ) × (σ →₀ ℕ)) ↪ ((σ →₀ ℕ) × (σ →₀ ℕ)) :=
    ⟨fun x => (q • x.1 + d, q • x.2), by
      rintro ⟨a, b⟩ ⟨a', b'⟩ eq
      apply Prod.ext
      · exact (nsmul_right_inj hq).mp (add_right_cancel (congrArg Prod.fst eq))
      · exact (nsmul_right_inj hq).mp (congrArg Prod.snd eq)⟩
  let small := Finset.HasAntidiagonal.antidiagonal k
  let large := Finset.HasAntidiagonal.antidiagonal (q • k + d)
  let g := fun x : (σ →₀ ℕ) × (σ →₀ ℕ) =>
    coeff x.1 F * coeff x.2 (expand q hq G)
  change (∑ x ∈ large, g x) =
    ∑ x ∈ small, coeff x.1 (cartier q d F) * coeff x.2 G
  have included : small.map emb ⊆ large := by
    intro x hx
    obtain ⟨⟨a, b⟩, hsum, rfl⟩ := Finset.mem_map.mp hx
    have h : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hsum
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    change q • a + d + q • b = q • k + d
    rw [← h, nsmul_add]
    ac_rfl
  have onlyMapped (x : (σ →₀ ℕ) × (σ →₀ ℕ)) (hx : x ∈ large) (notMap : x ∉ small.map emb) :
      g x = 0 := by
    by_cases divisible : ∀ i, q ∣ x.2 i
    · exfalso
      let j : σ →₀ ℕ := x.2.mapRange (fun z => z / q) (Nat.zero_div q)
      have xj : q • j = x.2 := by
        ext i
        simp only [j, Finsupp.nsmul_apply, nsmul_eq_mul, Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel' (divisible i)
      have eq : x.1 + x.2 = q • k + d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have less : j ≤ k := by
        intro i
        by_contra! bad
        have scale : q * (k i + 1) ≤ q * j i := Nat.mul_le_mul_left q bad
        have sum := congrArg (fun s : σ →₀ ℕ => s i) eq
        have scaled := congrArg (fun s : σ →₀ ℕ => s i) xj
        simp only [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul, Nat.cast_id] at sum scaled
        rw [Nat.mul_add, Nat.mul_one] at scale
        have smallDigit := bounded i
        omega
      apply notMap
      refine Finset.mem_map.mpr ⟨(k-j, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr (tsub_add_cancel_of_le less), ?_⟩
      apply Prod.ext
      · change q • (k-j) + d = x.1
        apply add_right_cancel (b := x.2)
        rw [eq, ← xj]
        calc
          q • (k-j) + d + q • j = q • ((k-j) + j) + d := by rw [nsmul_add]; ac_rfl
          _ = q • k + d := by rw [tsub_add_cancel_of_le less]
      · exact xj
    · push Not at divisible
      obtain ⟨i, hd⟩ := divisible
      simp [g, coeff_expand_of_not_dvd _ _ _ hd]
  rw [← Finset.sum_subset included onlyMapped, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  change coeff (q • x.1 + d) F * coeff (q • x.2) (expand q hq G) = _
  rw [coeff_expand_smul, coeff_cartier]

/-- A denominator fixed by radix Frobenius stays fixed after taking a
residue of a quotient. Only its numerator changes. -/
theorem cartier_quotient_step (q : ℕ) (hq : q ≠ 0) (d : σ →₀ ℕ) (bounded : ∀ i, d i < q)
    (P Q I : MvPowerSeries σ R) (inverse : Q * I = 1)
    (frobenius : expand q hq Q = Q ^ q) :
    cartier q d (P * I) = cartier q d (P * Q ^ (q - 1)) * I := by
  have expandedInverse : Q ^ q * expand q hq I = 1 := by
    rw [← frobenius, ← map_mul, inverse, map_one]
  have prevPow : Q ^ (q - 1) * Q = Q ^ q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have liftNumerator : P * I = (P * Q ^ (q - 1)) * expand q hq I := by
    calc
      P * I = ((P * Q ^ (q - 1)) * expand q hq I) * (Q * I) := by
        rw [show ((P * Q ^ (q - 1)) * expand q hq I) * (Q * I) =
          (P * ((Q ^ (q - 1) * Q) * expand q hq I)) * I by ac_rfl,
          prevPow, expandedInverse, mul_one]
      _ = _ := by rw [inverse, mul_one]
  rw [liftNumerator, cartier_expand_mul q hq d bounded]


/-- Coordinatewise support bound on a numerator or denominator. -/
def Fits (cap : σ → ℕ) (P : MvPowerSeries σ R) : Prop :=
  ∀ k i, cap i < k i → coeff k P = 0

theorem fits_mul {a b : σ → ℕ} {F G : MvPowerSeries σ R} (hF : Fits a F) (hG : Fits b G) :
    Fits (fun i => a i + b i) (F * G) := by
  classical
  intro n i overflow
  change a i + b i < n i at overflow
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro z hz
  have total := congrArg (fun e : σ →₀ ℕ => e i) (Finset.HasAntidiagonal.mem_antidiagonal.mp hz)
  simp only [Finsupp.add_apply] at total
  by_cases hl : a i < z.1 i
  · rw [hF _ _ hl, zero_mul]
  · have hr : b i < z.2 i := by omega
    rw [hG _ _ hr, mul_zero]

theorem fits_pow {cap : σ → ℕ} {Q : MvPowerSeries σ R} (hQ : Fits cap Q) (m : ℕ) :
    Fits (fun i => m * cap i) (Q ^ m) := by
  classical
  induction m with
  | zero =>
    intro n i overflow
    have neq : n ≠ 0 := by
      intro h
      simp [h] at overflow
    rw [pow_zero, coeff_one, if_neg neq]
  | succ m ih =>
    rw [pow_succ]
    simpa only [Nat.succ_mul] using fits_mul ih hQ

/-- The finite coefficient box for the numerator is invariant under the
residue step at a fixed denominator. -/
theorem fits_cartier_numerator {cap : σ → ℕ} {P Q : MvPowerSeries σ R}
    (hP : Fits cap P) (hQ : Fits cap Q)
    (q : ℕ) (hq : q ≠ 0) (d : σ →₀ ℕ) :
    Fits cap (cartier q d (P * Q ^ (q - 1))) := by
  have transfer := fits_mul hP (fits_pow hQ (q - 1))
  have bound (i : σ) : cap i + (q - 1) * cap i = q * cap i := by
    conv_rhs => rw [show q = q - 1 + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul, add_comm]
  intro n i out
  rw [coeff_cartier]
  apply transfer _ i
  simp only [bound, Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul]
  exact (Nat.mul_lt_mul_of_pos_left out (Nat.pos_of_ne_zero hq)).trans_le
    (Nat.le_add_right _ _)

/-- For a radix that is a power of the characteristic and acts trivially
on coefficients, the denominator really has the needed Frobenius identity. -/
theorem expand_eq_power_of_fixed_coefficients (p b : ℕ) [ExpChar R p] (hp : p ≠ 0)
    (fixed : ∀ x : R, x ^ p ^ b = x) (Q : MvPowerSeries σ R) :
    expand (p ^ b) (pow_ne_zero b hp) Q = Q ^ p ^ b := by
  have h : iterateFrobenius R p b = RingHom.id R := RingHom.ext fun x => fixed x
  simpa only [h, map_id, RingHom.id_apply] using
    map_iterateFrobenius_expand p hp Q b

theorem finite_field_cartier_quotient_step {K : Type*} [Field K] [Fintype K]
    (p b : ℕ) [ExpChar K p] (hp : p ≠ 0) (size : Fintype.card K = p ^ b)
    (d : σ →₀ ℕ) (bounded : ∀ i, d i < p ^ b)
    (P Q I : MvPowerSeries σ K) (inverse : Q * I = 1) :
    cartier (p ^ b) d (P * I) = cartier (p ^ b) d (P * Q ^ (p ^ b - 1)) * I := by
  apply cartier_quotient_step (p ^ b) (pow_ne_zero b hp) d bounded P Q I inverse
  apply expand_eq_power_of_fixed_coefficients p b hp
  intro x
  rw [← size, FiniteField.pow_card]

end PvsNP.CartierLinearSweep

theorem solution {σ K : Type} [Field K] [Fintype K]
    (p b : ℕ) [ExpChar K p] (hp : p ≠ 0) (size : Fintype.card K = p ^ b)
    (cap : σ → ℕ) (d : σ →₀ ℕ) (bounded : ∀ i, d i < p ^ b)
    (P Q I : MvPowerSeries σ K) (inverse : Q * I = 1)
    (hP : ∀ k i, cap i < k i → MvPowerSeries.coeff k P = 0)
    (hQ : ∀ k i, cap i < k i → MvPowerSeries.coeff k Q = 0) :
    let select : MvPowerSeries σ K → MvPowerSeries σ K :=
      fun F k => MvPowerSeries.coeff ((p ^ b) • k + d) F
    select (P * I) = select (P * Q ^ (p ^ b - 1)) * I ∧
      ∀ k i, cap i < k i → MvPowerSeries.coeff k (select (P * Q ^ (p ^ b - 1))) = 0 := by
  exact ⟨
    PvsNP.CartierLinearSweep.finite_field_cartier_quotient_step p b hp size d bounded P Q I inverse,
    PvsNP.CartierLinearSweep.fits_cartier_numerator hP hQ (p ^ b) (pow_ne_zero b hp) d⟩
