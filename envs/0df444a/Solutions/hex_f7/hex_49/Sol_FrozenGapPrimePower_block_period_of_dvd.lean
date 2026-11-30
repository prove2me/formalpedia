-- Prove2me | solution 1 for FrozenGapPrimePower.block_period_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:22:11.52869+00:00
-- url     : https://prove2.me/submissions/6f4a33b4-c12f-42fd-bea7-d4c33c5c41ee

import Mathlib

/-!
# Block-period obstruction for aligned two-block words

Let `0 < A < D` be coprime integers, `q ≥ 2`, `m ≥ 1`, `k = q m`, and let `v` be a binary mask of
length `k`. Put `T = Σ_{i < k, v_i} A^(k-1-i) D^i` and
`Φ = Σ_{j < q} A^((q-1-j) m) D^(j m)` (the homogenized form of `1 + z^m + ⋯ + z^((q-1) m)`;
for `k = p^r`, `m = p^(r-1)` this is the cyclotomic factor `Φ_{p^r}(D, A)`). Main result
(`block_period_of_dvd`): if `Φ ∣ c T` and `gcd(Φ, c) < D - A`, then the mask has period `m`.

Proof. Write the mask in `q` blocks of length `m` with block values `F_j`
(`F_j = Σ_{t<m, v_{jm+t}} A^(m-1-t) D^t`), and put `a = A^m`, `d = D^m`. Then
`T = Σ_j a^(q-1-j) d^j F_j = F_{q-1} Φ + a H` with `H = Σ_{j<q-1} a^(q-2-j) d^j (F_j - F_{q-1})`.
Since `Φ` is coprime to `a`, `Φ ∣ c H`, hence `Φ ∣ gcd(Φ, c) · |H|`. As `|F_j - F_{q-1}| ≤ S_m`
with `(D - A) S_m = d - a`, one gets `(D - A)|H| ≤ d^(q-1) - a^(q-1) < Φ`; with
`gcd(Φ, c) < D - A` this forces `H = 0`. A vanishing sum `Σ_j x^(n-1-j) y^j e_j` with `x`, `y`
coprime and `|e_j| < y` has all `e_j = 0` (reduce modulo `y`); applied twice (to the blocks,
then to the letters) this gives `F_j = F_{q-1}` letterwise, i.e. period `m`.

Application: for frozen-gap words `X`, `Y` with equal letter counts (common slope `A = 3^p`,
denominator `D = 2^K`) arranged along a mask `v` of length `k = q m`, integral closure gives
`(D - A) S_k ∣ B_X S_k + c T` with `c = B_Y - B_X`, and `Φ ∣ S_k`, so `Φ ∣ c T`; when
`gcd(Φ, c) < D - A` the mask must have period `m`.

The symbolic part is the elementary cyclotomic remainder computation; the rotation-carry method
follows Mahler (rStation 4, v1) and K. Knight, "Collatz high cycles do not exist", Discrete
Mathematics (2026).
-/

namespace FrozenGapPrimePower

/-! ## Weighted sums -/

theorem sum_succ (x y : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), x ^ (n + 1 - 1 - j) * y ^ j * f j =
      x ^ n * f 0 + y * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j * f (j + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ]
    ring

theorem S_succ (x y : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), x ^ (n + 1 - 1 - j) * y ^ j =
      x ^ n + y * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ]
    ring

/-- `(y - x) Σ_{j<n} x^(n-1-j) y^j = y^n - x^n`. -/
theorem geom (x y : ℤ) (n : ℕ) :
    (y - x) * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j = y ^ n - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    linear_combination y * ih

/-- A vanishing weighted sum with small digits has zero digits. -/
theorem digits_zero (x y : ℤ) (hcop : IsCoprime y x) :
    ∀ (n : ℕ) (e : ℕ → ℤ), (∀ j, j < n → |e j| < y) →
      ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j * e j = 0 → ∀ j, j < n → e j = 0 := by
  intro n
  induction n with
  | zero => intro e _ _ j hj; omega
  | succ n ih =>
    intro e he hsum j hj
    rw [sum_succ] at hsum
    have hy : 0 < y := lt_of_le_of_lt (abs_nonneg _) (he 0 (by omega))
    have h0 : y ∣ x ^ n * e 0 :=
      ⟨-∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j * e (j + 1), by linarith⟩
    have e0 : e 0 = 0 :=
      Int.eq_zero_of_abs_lt_dvd (hcop.pow_right.dvd_of_dvd_mul_left h0) (he 0 (by omega))
    rw [e0, mul_zero, zero_add] at hsum
    have hrest := (mul_eq_zero.mp hsum).resolve_left hy.ne'
    have := ih (fun j => e (j + 1)) (fun j hj => he (j + 1) (by omega)) hrest
    cases j with
    | zero => exact e0
    | succ j => exact this j (by omega)

/-- Splitting a weighted sum of length `q m` into `q` blocks of length `m`. -/
theorem block_sum (A D : ℤ) (m : ℕ) :
    ∀ (q : ℕ) (f : ℕ → ℤ), ∑ i ∈ Finset.range (q * m), A ^ (q * m - 1 - i) * D ^ i * f i =
      ∑ j ∈ Finset.range q, (A ^ m) ^ (q - 1 - j) * (D ^ m) ^ j *
        ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * f (j * m + t) := by
  intro q
  induction q with
  | zero => intro f; simp
  | succ q ih =>
    intro f
    rw [show (q + 1) * m = m + q * m by ring, Finset.sum_range_add, sum_succ (A ^ m) (D ^ m)]
    have h1 : ∑ x ∈ Finset.range m, A ^ (m + q * m - 1 - x) * D ^ x * f x =
        (A ^ m) ^ q * ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * f (0 * m + t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [show m + q * m - 1 - t = q * m + (m - 1 - t) by omega, pow_add, ← pow_mul,
        zero_mul, zero_add, mul_comm m q]
      ring
    have h2 : ∑ x ∈ Finset.range (q * m), A ^ (m + q * m - 1 - (m + x)) * D ^ (m + x) * f (m + x) =
        D ^ m * ∑ i ∈ Finset.range (q * m), A ^ (q * m - 1 - i) * D ^ i * f (m + i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show m + q * m - 1 - (m + i) = q * m - 1 - i by omega, pow_add]
      ring
    rw [h1, h2, ih (fun i => f (m + i))]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [show m + (j * m + t) = (j + 1) * m + t by ring]

/-! ## The abstract theorem -/

/-- **Block-period obstruction.** If `Φ ∣ c T` and `gcd(Φ, c) < D - A`, the mask `v` has
period `m` on `[0, q m)`. -/
theorem block_period_of_dvd (A D c : ℤ) (q m : ℕ) (v : ℕ → Bool) (hA : 0 < A) (hAD : A < D)
    (hcop : IsCoprime A D) (hq : 2 ≤ q) (hm : 0 < m)
    (hsmall : (Int.gcd (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) c : ℤ) < D - A)
    (hdiv : (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) ∣
      c * ∑ i ∈ Finset.range (q * m), (if v i then A ^ (q * m - 1 - i) * D ^ i else 0)) :
    ∀ i, i + m < q * m → v i = v (i + m) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hD : 0 < D := by linarith
  have hδ : 0 < D - A := by linarith
  -- letters as integers
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, ∀ i, f i = if v i then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hf01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := fun i => by rw [hf]; split_ifs <;> norm_num
  -- block values
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = A ^ m := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = D ^ m := ⟨_, rfl⟩
  obtain ⟨Sm, hSm⟩ : ∃ Sm : ℤ, Sm = ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ,
      ∀ j, F j = ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * f (j * m + t) := ⟨_, fun _ => rfl⟩
  have hFb : ∀ j, 0 ≤ F j ∧ F j ≤ Sm := by
    intro j
    rw [hF, hSm]
    constructor
    · exact Finset.sum_nonneg (fun t _ => mul_nonneg (by positivity) (hf01 _).1)
    · apply Finset.sum_le_sum
      intro t _
      have := (hf01 (j * m + t)).2
      have h0 : 0 ≤ A ^ (m - 1 - t) * D ^ t := by positivity
      nlinarith
  have hgeomm : (D - A) * Sm = d - a := by rw [hSm, ha, hd]; exact geom A D m
  have hSm0 : 0 ≤ Sm := by rw [hSm]; exact Finset.sum_nonneg (fun t _ => by positivity)
  have ha0 : 0 < a := by rw [ha]; positivity
  have had : a < d := by rw [ha, hd]; exact pow_lt_pow_left₀ hAD hA.le hm.ne'
  have hda : IsCoprime d a := by rw [ha, hd]; exact hcop.symm.pow
  have hd0 : 0 < d := by linarith
  have hw : ∀ i j : ℕ, 0 ≤ a ^ i * d ^ j := fun i j =>
    mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg hd0.le _)
  -- the mask sum in blocks
  have hT : ∑ i ∈ Finset.range ((q' + 1) * m), (if v i then A ^ ((q' + 1) * m - 1 - i) * D ^ i else 0)
      = ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j * F j := by
    have e1 : ∑ i ∈ Finset.range ((q' + 1) * m),
        (if v i then A ^ ((q' + 1) * m - 1 - i) * D ^ i else 0) =
        ∑ i ∈ Finset.range ((q' + 1) * m), A ^ ((q' + 1) * m - 1 - i) * D ^ i * f i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hf]
      split_ifs <;> ring
    rw [e1, block_sum A D m (q' + 1) f]
    apply Finset.sum_congr rfl
    intro j _
    rw [hF j, ha, hd]
  have hΦ : ∑ j ∈ Finset.range (q' + 1), A ^ ((q' + 1 - 1 - j) * m) * D ^ (j * m) =
      ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [ha, hd, ← pow_mul, ← pow_mul, mul_comm m, mul_comm m]
  rw [hT, hΦ] at hdiv
  rw [hΦ] at hsmall
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℤ, Φ = ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = ∑ j ∈ Finset.range q', a ^ (q' - 1 - j) * d ^ j := ⟨_, rfl⟩
  have hΦR : Φ = d ^ q' + a * R := by
    rw [hΦdef, hR, Finset.sum_range_succ, Finset.mul_sum, add_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show q' + 1 - 1 - j = (q' - 1 - j) + 1 by omega, pow_succ]
      ring
  have hR0 : 0 ≤ R := by rw [hR]; exact Finset.sum_nonneg (fun j _ => hw _ _)
  have hgeomq : (d - a) * R = d ^ q' - a ^ q' := by rw [hR]; exact geom a d q'
  rw [← hΦdef] at hdiv hsmall
  -- the remainder `H`
  obtain ⟨H, hH⟩ : ∃ H : ℤ, H = ∑ j ∈ Finset.range q', a ^ (q' - 1 - j) * d ^ j * (F j - F q') :=
    ⟨_, rfl⟩
  have hTdec : ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j * F j =
      F q' * Φ + a * H := by
    have key : ∑ j ∈ Finset.range q', a ^ (q' + 1 - 1 - j) * d ^ j * F j =
        F q' * ∑ j ∈ Finset.range q', a ^ (q' + 1 - 1 - j) * d ^ j + a * H := by
      rw [hH, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show q' + 1 - 1 - j = (q' - 1 - j) + 1 by omega, pow_succ]
      ring
    rw [hΦdef, Finset.sum_range_succ, Finset.sum_range_succ, key]
    ring
  rw [hTdec] at hdiv
  -- `Φ` is coprime to `a`, so `Φ ∣ c H`
  have hΦa : IsCoprime Φ a := by
    obtain ⟨u, w, huw⟩ := hda.pow_left (m := q')
    refine ⟨u, w - u * R, ?_⟩
    rw [hΦR]
    linear_combination huw
  have hΦcH : Φ ∣ c * H := by
    have h1 : Φ ∣ a * (c * H) := by
      have h2 : Φ ∣ c * (F q' * Φ + a * H) - c * F q' * Φ := dvd_sub hdiv (dvd_mul_left _ _)
      rw [show c * (F q' * Φ + a * H) - c * F q' * Φ = a * (c * H) by ring] at h2
      exact h2
    exact hΦa.dvd_of_dvd_mul_left h1
  -- size of `H`
  have hdq : d ^ q' ≤ Φ := by
    rw [hΦR]
    have : 0 ≤ a * R := mul_nonneg ha0.le hR0
    linarith
  have hHabs : (D - A) * |H| ≤ d ^ q' - a ^ q' := by
    have h1 : |H| ≤ Sm * R := by
      rw [hH, hR, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [abs_mul, abs_of_nonneg (hw (q' - 1 - j) j)]
      have hG : |F j - F q'| ≤ Sm := by
        rw [abs_le]
        constructor <;> linarith [hFb j, hFb q']
      have h0 := hw (q' - 1 - j) j
      nlinarith
    calc (D - A) * |H| ≤ (D - A) * (Sm * R) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = (d - a) * R := by rw [← hgeomm]; ring
      _ = d ^ q' - a ^ q' := hgeomq
  have hH0 : H = 0 := by
    by_contra hne
    have hΦpos : 0 < Φ := lt_of_lt_of_le (pow_pos hd0 _) hdq
    -- `Φ ∣ gcd(Φ, c) · |H|`
    have hdvd : Φ.natAbs ∣ Int.gcd Φ c * H.natAbs := by
      have h1 : ((Φ.natAbs : ℕ) : ℤ) ∣ c * H := Int.natAbs_dvd.mpr hΦcH
      have h2 : ((Φ.natAbs : ℕ) : ℤ) ∣ Φ * H := Int.natAbs_dvd.mpr (dvd_mul_right _ _)
      have h3 := Int.dvd_gcd h1 h2
      rw [Int.gcd_mul_right, Int.gcd_comm] at h3
      exact h3
    have hle : Φ.natAbs ≤ Int.gcd Φ c * H.natAbs :=
      Nat.le_of_dvd (Nat.mul_pos (Int.gcd_pos_of_ne_zero_left _ hΦpos.ne') (Int.natAbs_pos.mpr hne))
        hdvd
    have hleZ : Φ ≤ (Int.gcd Φ c : ℤ) * |H| := by
      have := (Nat.cast_le (α := ℤ)).mpr hle
      push_cast [Int.natCast_natAbs, abs_of_pos hΦpos] at this
      exact this
    have hHpos : 0 < |H| := abs_pos.mpr hne
    have : (Int.gcd Φ c : ℤ) * |H| < (D - A) * |H| := mul_lt_mul_of_pos_right hsmall hHpos
    have : 0 ≤ a ^ q' := pow_nonneg ha0.le _
    linarith
  -- block values agree
  have hSmd : Sm < d := by nlinarith
  have hG : ∀ j, j < q' → F j - F q' = 0 := by
    apply digits_zero a d hda q' (fun j => F j - F q')
    · intro j _
      rw [abs_lt]
      constructor <;> linarith [hFb j, hFb q']
    · rw [← hH, hH0]
  -- letters agree
  have hlet : ∀ j, j < q' → ∀ t, t < m → f (j * m + t) = f (q' * m + t) := by
    intro j hj
    have h1 : ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * (f (j * m + t) - f (q' * m + t)) = 0 := by
      have := hG j hj
      rw [hF, hF, ← Finset.sum_sub_distrib] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro t _
      ring
    have hDA : IsCoprime D A := hcop.symm
    have h2 := digits_zero A D hDA m (fun t => f (j * m + t) - f (q' * m + t))
      (fun t _ => by
        rw [abs_lt]
        constructor <;> linarith [hf01 (j * m + t), hf01 (q' * m + t)]) h1
    intro t ht
    have := h2 t ht
    linarith
  have hlet' : ∀ j, j ≤ q' → ∀ t, t < m → f (j * m + t) = f (q' * m + t) := by
    intro j hj t ht
    rcases Nat.lt_or_ge j q' with h | h
    · exact hlet j h t ht
    · rw [show j = q' by omega]
  intro i hi
  have hfi : f i = f (i + m) := by
    obtain ⟨j, t, hjt, htm⟩ : ∃ j t, i = j * m + t ∧ t < m :=
      ⟨i / m, i % m, by rw [mul_comm]; exact (Nat.div_add_mod i m).symm, Nat.mod_lt _ hm⟩
    have hj : j < q' := by
      have : j * m < q' * m := by
        have : (q' + 1) * m = q' * m + m := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    rw [hjt, show j * m + t + m = (j + 1) * m + t by ring, hlet' j hj.le t htm,
      hlet' (j + 1) hj t htm]
  rw [hf, hf] at hfi
  revert hfi
  cases v i <;> cases v (i + m) <;> decide

/-- The hypotheses are satisfiable by a nonconstant mask: `A = 3`, `D = 5`, `c = 1`, `q = 2`,
`m = 2` and the mask `1010` (`Φ = 3^2 + 5^2 = 34`, `T = 3^3 + 3 · 5^2 = 102 = 3 · 34`,
`gcd(34, 1) = 1 < 2`). -/
theorem block_period_example :
    (Int.gcd (∑ j ∈ Finset.range 2, (3 : ℤ) ^ ((2 - 1 - j) * 2) * 5 ^ (j * 2)) 1 : ℤ) < 5 - 3 ∧
      (∑ j ∈ Finset.range 2, (3 : ℤ) ^ ((2 - 1 - j) * 2) * 5 ^ (j * 2)) ∣
        1 * ∑ i ∈ Finset.range (2 * 2),
          (if (fun i => decide (i % 2 = 0) : ℕ → Bool) i then (3 : ℤ) ^ (2 * 2 - 1 - i) * 5 ^ i
            else 0) := by
  norm_num [Finset.sum_range_succ]

end FrozenGapPrimePower

theorem solution (A D c : ℤ) (q m : ℕ) (v : ℕ → Bool) (hA : 0 < A) (hAD : A < D)
    (hcop : IsCoprime A D) (hq : 2 ≤ q) (hm : 0 < m)
    (hsmall : (Int.gcd (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) c : ℤ) < D - A)
    (hdiv : (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) ∣
      c * ∑ i ∈ Finset.range (q * m), (if v i then A ^ (q * m - 1 - i) * D ^ i else 0)) :
    ∀ i, i + m < q * m → v i = v (i + m) :=
  FrozenGapPrimePower.block_period_of_dvd A D c q m v hA hAD hcop hq hm hsmall hdiv
