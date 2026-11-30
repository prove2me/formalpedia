-- Prove2me | solution 1 for FrozenGapNativeSpread.native_spread_no_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:49:10.964745+00:00
-- url     : https://prove2.me/submissions/15e6ce9c-28aa-4926-8915-6cc60a43e1d5

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Native carry-spread ceiling for equal-count frozen-gap blocks

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), take blocks
`X₀, …, X_{k-1}`, all with `U` letters `1` and `V` letters `2`, so all with slope `A = 3^(7U+10V)`
and denominator `D = 2^(11U+16V)`, with `A < D`, and not all equal. Main result
(`native_spread_no_fixed_point`): if `U ≤ 154`, the concatenation `X₀ ⋯ X_{k-1}` has no integer
fixed point.

Proof. The concatenation has intercept `Σ_j A^(k-1-j) D^j B_j` (`B_j` the block intercepts) and
defect `D^k - A^k = (D - A) S_k`, so an integer fixed point gives `S_k ∣ Σ_j A^(k-1-j) D^j B_j`.
Equal-count intercepts are congruent modulo `C = 35 · 2^11 · 3^3` (residues modulo `3^3 · 7`, `5`
and `2^11` are fixed by the counts) and distinct for distinct blocks (first differing letter,
2-adically). As `S_k` is prime to `6`, the digits `d_j = 35 (B_j - B_{x₀}) / C` satisfy
`S_k ∣ Σ_j A^(k-1-j) D^j d_j`, so the abstract carry-spread inequality (`carry_spread`, proved here
in full) gives `max d - min d ≥ D + A`. On the other hand `0 ≤ B_j` and, tracking
`F_w(0) + 189/139` forward, `901693 B + 1226043 D ≤ C · 2187^U · 65536^V`; with
`35 · 2187^U ≤ 901693 · 2048^U` (true exactly for `U ≤ 154`) this gives `35 B_j < C D`, hence
`max d - min d < D`, a contradiction.

The rotation-carry method follows Mahler (rStation 4, v1) and K. Knight, "Collatz high cycles
do not exist", Discrete Mathematics (2026).
-/


namespace CarrySpreadAbstract

/-- The weighted numerator `H [c₀, …, c_{k-1}] = Σ_j A^(k-1-j) D^j c_j`, by recursion. -/
def H (A D : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => A ^ xs.length * x + D * H A D xs

theorem H_append (A D : ℤ) (u v : List ℤ) :
    H A D (u ++ v) = A ^ v.length * H A D u + D ^ u.length * H A D v := by
  induction u with
  | nil => simp [H]
  | cons x u ih =>
    simp only [List.cons_append, H, List.length_append, List.length_cons, ih]
    ring

theorem H_single (A D x : ℤ) : H A D [x] = x := by simp [H]

theorem sum_succ (A D : ℤ) (f : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), A ^ (k + 1 - 1 - j) * D ^ j * f j =
      A ^ k * f 0 + D * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j * f (j + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, pow_succ]
    ring

theorem S_succ (A D : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), A ^ (k + 1 - 1 - j) * D ^ j =
      A ^ k + D * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, pow_succ]
    ring

theorem H_map_range (A D : ℤ) (f : ℕ → ℤ) (k : ℕ) :
    H A D ((List.range k).map f) = ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j * f j := by
  induction k generalizing f with
  | zero => simp [H]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, H, List.length_map,
      List.length_range, ih, sum_succ]
    rfl

/-- `(D - A) S_k = D^k - A^k`. -/
theorem geom (A D : ℤ) (k : ℕ) :
    (D - A) * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j = D ^ k - A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [S_succ]
    linear_combination D * ih

/-- A sequence of period `k` is determined by its values below `k`. -/
theorem per_mod (f : ℕ → ℤ) (k : ℕ) (hper : ∀ i, f (i + k) = f i) (i : ℕ) : f i = f (i % k) := by
  have h : ∀ t r, f (r + t * k) = f r := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih => rw [show r + (t + 1) * k = r + t * k + k by ring, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div i k]
  rw [mul_comm, h]

/-- A periodic sequence that takes the value `c₀` but is not constant enters `c₀` from a
different value. -/
theorem entry (j : ℕ → ℤ) (k : ℕ) (hk : 0 < k) (hper : ∀ i, j (i + k) = j i) (c₀ : ℤ) (i₀ : ℕ)
    (h₀ : j i₀ = c₀) (hne : ∃ i, j i ≠ c₀) : ∃ i, j (i + 1) = c₀ ∧ j i ≠ c₀ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, hi⟩ := hne
  have hpt : ∀ t, j (i₀ + t * k) = c₀ := by
    intro t
    induction t with
    | zero => simpa using h₀
    | succ t ih => rw [show i₀ + (t + 1) * k = i₀ + t * k + k by ring, hper, ih]
  obtain ⟨p, hpdef⟩ : ∃ p, p = i₀ + i * k := ⟨_, rfl⟩
  have hp : j p = c₀ := by rw [hpdef]; exact hpt i
  have hip : i ≤ p := by
    have := Nat.le_mul_of_pos_right i hk
    omega
  have back : ∀ s, s ≤ p → j (p - s) = c₀ := by
    intro s
    induction s with
    | zero => intro _; simpa using hp
    | succ s ih =>
      intro hs
      apply hcon
      rw [show p - (s + 1) + 1 = p - s by omega]
      exact ih (by omega)
  have := back (p - i) (by omega)
  rw [show p - (p - i) = i by omega] at this
  exact hi this

/-- **Carry-spread inequality.** -/
theorem carry_spread (A D : ℤ) (b : List ℤ) (m M : ℤ) (hA : 0 < A) (hAD : A < D)
    (hcop : IsCoprime A D) (hk : 2 ≤ b.length) (hne : ∃ x ∈ b, ∃ y ∈ b, x ≠ y)
    (hm : ∀ x ∈ b, m ≤ x) (hM : ∀ x ∈ b, x ≤ M)
    (hdiv : (∑ j ∈ Finset.range b.length, A ^ (b.length - 1 - j) * D ^ j) ∣
            (∑ j ∈ Finset.range b.length, A ^ (b.length - 1 - j) * D ^ j * b.getD j 0)) :
    D + A ≤ M - m := by
  have hD : 0 < D := by linarith
  have hδ : 0 < D - A := by linarith
  obtain ⟨k, hkdef⟩ : ∃ k, b.length = k := ⟨_, rfl⟩
  rw [hkdef] at hdiv hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  -- digits, extended periodically
  obtain ⟨bf, hbf⟩ : ∃ bf : ℕ → ℤ, ∀ i, bf i = b.getD (i % (k' + 1)) 0 := ⟨_, fun _ => rfl⟩
  have hbper : ∀ i, bf (i + (k' + 1)) = bf i := by
    intro i; rw [hbf, hbf, Nat.add_mod_right]
  have hbmem : ∀ i, bf i ∈ b := by
    intro i
    rw [hbf, List.getD_eq_getElem _ _ (by rw [hkdef]; exact Nat.mod_lt _ (by omega))]
    exact List.getElem_mem _
  -- cyclic rotations and the scale `S`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → List ℤ, ∀ i, c i = (List.range (k' + 1)).map (fun t => bf (i + t)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ∑ j ∈ Finset.range (k' + 1), A ^ (k' + 1 - 1 - j) * D ^ j :=
    ⟨_, rfl⟩
  have hgeom : (D - A) * S = D ^ (k' + 1) - A ^ (k' + 1) := by rw [hS]; exact geom A D (k' + 1)
  have hS' : S = A ^ k' + D * ∑ j ∈ Finset.range k', A ^ (k' - 1 - j) * D ^ j := by
    rw [hS]; exact S_succ A D k'
  have hS0 : 0 ≤ ∑ j ∈ Finset.range k', A ^ (k' - 1 - j) * D ^ j :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have hSpos : 0 < S := by rw [hS']; positivity
  have hSD : IsCoprime S D := by
    obtain ⟨u, v, huv⟩ := (hcop.pow_left (m := k')).symm
    refine ⟨v, u - v * ∑ j ∈ Finset.range k', A ^ (k' - 1 - j) * D ^ j, ?_⟩
    rw [hS']
    linear_combination huv
  have hN0 : H A D (c 0) =
      ∑ j ∈ Finset.range (k' + 1), A ^ (k' + 1 - 1 - j) * D ^ j * b.getD j 0 := by
    rw [hc, H_map_range]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [hbf, zero_add, Nat.mod_eq_of_lt ht]
  -- the rotation identity
  have hrot : ∀ i, D * H A D (c (i + 1)) = A * H A D (c i) + (D - A) * S * bf i := by
    intro i
    have e1 : c i = bf i :: (List.range k').map (fun t => bf (i + 1 + t)) := by
      rw [hc, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply]
      rw [show i + Nat.succ t = i + 1 + t by omega]
    have e2 : c (i + 1) = (List.range k').map (fun t => bf (i + 1 + t)) ++ [bf i] := by
      rw [hc, List.range_succ, List.map_append, List.map_singleton,
        show i + 1 + k' = i + (k' + 1) by omega, hbper]
    rw [e1, e2, H_append, H_single]
    simp only [H, List.length_map, List.length_range, List.length_singleton]
    linear_combination (-bf i) * hgeom
  -- divisibility survives every rotation
  have hdivall : ∀ i, S ∣ H A D (c i) := by
    intro i
    induction i with
    | zero => rw [hN0, hS]; exact hdiv
    | succ i ih =>
      apply hSD.dvd_of_dvd_mul_left
      rw [hrot]
      exact dvd_add (dvd_mul_of_dvd_right ih _) ⟨(D - A) * bf i, by ring⟩
  -- integral carries
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℤ, ∀ i, H A D (c i) = S * j i :=
    ⟨fun i => H A D (c i) / S, fun i => (Int.mul_ediv_cancel' (hdivall i)).symm⟩
  have hrec : ∀ i, D * j (i + 1) = A * j i + (D - A) * bf i := by
    intro i
    have h := hrot i
    rw [hj, hj] at h
    apply mul_left_cancel₀ hSpos.ne'
    linear_combination h
  have hjper : ∀ i, j (i + (k' + 1)) = j i := by
    intro i
    have hci : c (i + (k' + 1)) = c i := by
      rw [hc, hc]
      apply List.map_congr_left
      intro t _
      rw [show i + (k' + 1) + t = (i + t) + (k' + 1) by ring, hbper]
    have h2 := hj (i + (k' + 1))
    rw [hci, hj i] at h2
    exact (mul_left_cancel₀ hSpos.ne' h2).symm
  -- all carries are congruent modulo `D - A`
  have hAδ : IsCoprime (D - A) A := by
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨v, u + v, by linear_combination huv⟩
  have hcong : ∀ i, (D - A) ∣ j i - j 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : (D - A) ∣ A * (j (i + 1) - j i) := ⟨bf i - j (i + 1), by linear_combination hrec i⟩
      have h2 := hAδ.dvd_of_dvd_mul_left h1
      have h3 := dvd_add h2 ih
      rwa [show j (i + 1) - j i + (j i - j 0) = j (i + 1) - j 0 by ring] at h3
  have hcong2 : ∀ i i', (D - A) ∣ j i - j i' := by
    intro i i'
    have := dvd_sub (hcong i) (hcong i')
    rwa [show j i - j 0 - (j i' - j 0) = j i - j i' by ring] at this
  -- the carries are not constant
  have hnc : ¬ ∀ i, j i = j 0 := by
    intro hall
    have hb : ∀ i, bf i = j 0 := by
      intro i
      have h := hrec i
      rw [hall (i + 1), hall i] at h
      have h' : (D - A) * (bf i - j 0) = 0 := by linear_combination (-1 : ℤ) * h
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · linarith
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    obtain ⟨ix, hix, hx'⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨iy, hiy, hy'⟩ := List.mem_iff_getElem.mp hy
    have ex : bf ix = x := by
      rw [hbf, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ hix, hx']
    have ey : bf iy = y := by
      rw [hbf, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ hiy, hy']
    exact hxy (by rw [← ex, ← ey, hb ix, hb iy])
  -- extreme carries
  obtain ⟨iM, _, hmax⟩ := Finset.exists_max_image (Finset.range (k' + 1)) j ⟨0, by simp⟩
  obtain ⟨im, _, hmin⟩ := Finset.exists_min_image (Finset.range (k' + 1)) j ⟨0, by simp⟩
  have hle : ∀ i, j i ≤ j iM := fun i => by
    rw [per_mod j (k' + 1) hjper i]
    exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hge : ∀ i, j im ≤ j i := fun i => by
    rw [per_mod j (k' + 1) hjper i]
    exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hneM : ∃ i, j i ≠ j iM := by
    by_contra h
    push_neg at h
    exact hnc (fun i => by rw [h i, h 0])
  have hnem : ∃ i, j i ≠ j im := by
    by_contra h
    push_neg at h
    exact hnc (fun i => by rw [h i, h 0])
  obtain ⟨i1, hi1, hi1'⟩ := entry j (k' + 1) (by omega) hjper (j iM) iM rfl hneM
  obtain ⟨i2, hi2, hi2'⟩ := entry j (k' + 1) (by omega) hjper (j im) im rfl hnem
  have gap1 : j i1 + (D - A) ≤ j iM := by
    have hpos : 0 < j iM - j i1 := by
      have := hle i1
      have : j i1 ≠ j iM := hi1'
      omega
    have := Int.le_of_dvd hpos (hcong2 iM i1)
    linarith
  have gap2 : j im + (D - A) ≤ j i2 := by
    have hpos : 0 < j i2 - j im := by
      have := hge i2
      have : j i2 ≠ j im := hi2'
      omega
    have := Int.le_of_dvd hpos (hcong2 i2 im)
    linarith
  have gap3 : j im + (D - A) ≤ j iM := by
    have hne3 : j iM ≠ j im := by
      intro h
      obtain ⟨i, hi⟩ := hneM
      exact hi (le_antisymm (hle i) (by rw [h]; exact hge i))
    have hpos : 0 < j iM - j im := by
      have := hge iM
      omega
    have := Int.le_of_dvd hpos (hcong2 iM im)
    linarith
  -- digits at the two entries
  have hb1 : j iM + A ≤ bf i1 := by
    have e : (D - A) * bf i1 = D * j iM - A * j i1 := by rw [← hi1]; linarith [hrec i1]
    have h1 := mul_le_mul_of_nonneg_left gap1 hA.le
    have h2 : (D - A) * (j iM + A) ≤ (D - A) * bf i1 := by rw [e]; nlinarith
    exact le_of_mul_le_mul_left h2 hδ
  have hb2 : bf i2 ≤ j im - A := by
    have e : (D - A) * bf i2 = D * j im - A * j i2 := by rw [← hi2]; linarith [hrec i2]
    have h1 := mul_le_mul_of_nonneg_left gap2 hA.le
    have h2 : (D - A) * bf i2 ≤ (D - A) * (j im - A) := by rw [e]; nlinarith
    exact le_of_mul_le_mul_left h2 hδ
  have h3 := hM _ (hbmem i1)
  have h4 := hm _ (hbmem i2)
  linarith


end CarrySpreadAbstract

namespace FrozenGapNativeSpread

open BalancedFrozenGap

/-! ## Integer data of the composite -/

/-- Slope numerator of a letter. -/
def slope (b : Bool) : ℤ := if b then 59049 else 2187

/-- Intercept numerator of a letter. -/
def icpt (b : Bool) : ℤ := if b then 5103 else 189

/-- Denominator of a letter. -/
def denom (b : Bool) : ℤ := if b then 65536 else 2048

/-- Slope numerator `A` of the composite of a word. -/
def cA : List Bool → ℤ
  | [] => 1
  | b :: w => cA w * slope b

/-- Denominator `D` of the composite of a word. -/
def cD : List Bool → ℤ
  | [] => 1
  | b :: w => cD w * denom b

/-- Intercept numerator `B` of the composite of a word. -/
def cB : List Bool → ℤ
  | [] => 0
  | b :: w => cA w * icpt b + cB w * denom b

/-- Exponent of `3` in `A`. -/
def pe : List Bool → ℕ
  | [] => 0
  | b :: w => pe w + if b then 10 else 7

/-- Exponent of `2` in `D`. -/
def ke : List Bool → ℕ
  | [] => 0
  | b :: w => ke w + if b then 16 else 11

theorem cA_eq (w : List Bool) : cA w = 3 ^ pe w := by
  induction w with
  | nil => simp [cA, pe]
  | cons b w ih => cases b <;> simp [cA, pe, ih, slope, pow_add]

theorem cD_eq (w : List Bool) : cD w = 2 ^ ke w := by
  induction w with
  | nil => simp [cD, ke]
  | cons b w ih => cases b <;> simp [cD, ke, ih, denom, pow_add]

theorem pe_eq_count (w : List Bool) : pe w = 7 * w.count false + 10 * w.count true := by
  induction w with
  | nil => simp [pe]
  | cons b w ih => cases b <;> simp [pe, ih] <;> omega

theorem ke_eq_count (w : List Bool) : ke w = 11 * w.count false + 16 * w.count true := by
  induction w with
  | nil => simp [ke]
  | cons b w ih => cases b <;> simp [ke, ih] <;> omega

theorem cD_pos (w : List Bool) : 0 < cD w := by
  rw [cD_eq]; positivity

/-- The composite map of a word is `x ↦ (A x + B) / D`. -/
theorem wordMap_eq (w : List Bool) (x : ℚ) :
    wordMap w x = ((cA w : ℚ) * x + cB w) / cD w := by
  induction w generalizing x with
  | nil => simp [wordMap, cA, cB, cD]
  | cons b w ih =>
    have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
    cases b <;>
    · simp only [wordMap, ih, letterMap, cA, cB, cD, slope, icpt, denom]
      push_cast
      field_simp
      ring


/-- The closing condition `D - A ∣ B`. -/
def Closes (w : List Bool) : Prop := cD w - cA w ∣ cB w

/-- An integer fixed point of the composite is the same as `D - A ∣ B`. -/
theorem exists_int_fixed_iff (w : List Bool) :
    (∃ x : ℤ, wordMap w (x : ℚ) = x) ↔ Closes w := by
  have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
  constructor
  · rintro ⟨x, hx⟩
    rw [wordMap_eq, div_eq_iff hD] at hx
    have hx' : cA w * x + cB w = x * cD w := by exact_mod_cast hx
    exact ⟨x, by linear_combination hx'⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [wordMap_eq, div_eq_iff hD]
    have : cA w * x + cB w = x * cD w := by rw [hx]; ring
    exact_mod_cast this

/-! ## Algebra of composites -/

theorem cA_append (u v : List Bool) : cA (u ++ v) = cA u * cA v := by
  induction u with
  | nil => simp [cA]
  | cons b u ih => simp only [List.cons_append, cA, ih]; ring

theorem cD_append (u v : List Bool) : cD (u ++ v) = cD u * cD v := by
  induction u with
  | nil => simp [cD]
  | cons b u ih => simp only [List.cons_append, cD, ih]; ring

theorem cB_append (u v : List Bool) : cB (u ++ v) = cA v * cB u + cD u * cB v := by
  induction u with
  | nil => simp [cB, cD]
  | cons b u ih => simp only [List.cons_append, cB, cA_append, cD, ih]; ring

theorem pe_ge {w : List Bool} (hw : w ≠ []) : 7 ≤ pe w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> simp [pe]

theorem ke_ge {w : List Bool} (hw : w ≠ []) : 11 ≤ ke w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> simp [ke]

theorem isCoprime_add_mul {x y : ℤ} (h : IsCoprime x y) (z : ℤ) : IsCoprime (x + y * z) y := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, v - u * z, by linear_combination huv⟩

/-- The defect `D - A` of a nonempty word is coprime to every power of `2` and of `3`. -/
theorem delta_coprime {w : List Bool} (hw : w ≠ []) (m : ℕ) :
    IsCoprime (cD w - cA w) (2 ^ m) ∧ IsCoprime (cD w - cA w) (3 ^ m) := by
  rw [cA_eq, cD_eq]
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  obtain ⟨K, hK⟩ : ∃ K, ke w = K + 1 := ⟨ke w - 1, by have := ke_ge hw; omega⟩
  obtain ⟨p, hp⟩ : ∃ p, pe w = p + 1 := ⟨pe w - 1, by have := pe_ge hw; omega⟩
  rw [hK, hp]
  constructor
  · have h1 : IsCoprime (-(3 : ℤ) ^ (p + 1)) 2 := (h23.symm.pow_left).neg_left
    have h2 := isCoprime_add_mul h1 (2 ^ K)
    have e : (2 : ℤ) ^ (K + 1) - 3 ^ (p + 1) = -(3 : ℤ) ^ (p + 1) + 2 * 2 ^ K := by ring
    rw [e]
    exact h2.pow_right
  · have h1 : IsCoprime ((2 : ℤ) ^ (K + 1)) 3 := h23.pow_left
    have h2 := isCoprime_add_mul h1 (-(3 ^ p))
    have e : (2 : ℤ) ^ (K + 1) - 3 ^ (p + 1) = 2 ^ (K + 1) + 3 * -(3 ^ p) := by ring
    rw [e]
    exact h2.pow_right


/-! ## Blocks with common data -/

open CarrySpreadAbstract in
/-- Slope, denominator and intercept of a concatenation of blocks with a common slope and
denominator. -/
theorem flatten_data (A₀ D₀ : ℤ) :
    ∀ L : List (List Bool), (∀ x ∈ L, cA x = A₀ ∧ cD x = D₀) →
      cA L.flatten = A₀ ^ L.length ∧ cD L.flatten = D₀ ^ L.length ∧
        cB L.flatten = H A₀ D₀ (L.map cB) := by
  intro L
  induction L with
  | nil => intro _; simp [cA, cD, cB, H]
  | cons x L ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨hx1, hx2⟩ := h x List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · rw [List.flatten_cons, cA_append, h1, hx1, List.length_cons, pow_succ']
    · rw [List.flatten_cons, cD_append, h2, hx2, List.length_cons, pow_succ']
    · rw [List.flatten_cons, cB_append, h1, h3, hx2, List.map_cons, H, List.length_map]

open CarrySpreadAbstract in
theorem H_getD (A D : ℤ) (l : List ℤ) :
    H A D l = ∑ j ∈ Finset.range l.length, A ^ (l.length - 1 - j) * D ^ j * l.getD j 0 := by
  induction l with
  | nil => simp [H]
  | cons x xs ih =>
    rw [H, ih, List.length_cons, sum_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ]

open CarrySpreadAbstract in
theorem H_ones {α : Type} (A D : ℤ) (l : List α) :
    H A D (l.map fun _ => (1 : ℤ)) =
      ∑ j ∈ Finset.range l.length, A ^ (l.length - 1 - j) * D ^ j := by
  induction l with
  | nil => simp [H]
  | cons x xs ih =>
    rw [List.map_cons, H, List.length_map, ih, List.length_cons, S_succ, mul_one]

open CarrySpreadAbstract in
theorem H_affine {α : Type} (A D c B₀ : ℤ) (f g : α → ℤ) (l : List α)
    (h : ∀ x ∈ l, c * f x = g x - B₀) :
    c * H A D (l.map f) = H A D (l.map g) - B₀ * H A D (l.map fun _ => (1 : ℤ)) := by
  induction l with
  | nil => simp [H]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, H, List.length_map]
    linear_combination A ^ xs.length * hx + D * ih'

theorem two_le_length {α : Type} (l : List α) (x y : α) (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨c, l⟩⟩
  · simp at hx
  · simp only [List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · simp

/-! ## Residues of native intercepts -/

theorem cA_cons_false (w : List Bool) : cA (false :: w) = cA w * 2187 := rfl
theorem cA_cons_true (w : List Bool) : cA (true :: w) = cA w * 59049 := rfl
theorem cD_cons_false (w : List Bool) : cD (false :: w) = cD w * 2048 := rfl
theorem cD_cons_true (w : List Bool) : cD (true :: w) = cD w * 65536 := rfl
theorem cB_cons_false (w : List Bool) : cB (false :: w) = cA w * 189 + cB w * 2048 := rfl
theorem cB_cons_true (w : List Bool) : cB (true :: w) = cA w * 5103 + cB w * 65536 := rfl

theorem cA_counts {x y : List Bool} (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) : cA x = cA y := by
  rw [cA_eq, cA_eq, pe_eq_count, pe_eq_count, h1, h2]

theorem cD_counts {x y : List Bool} (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) : cD x = cD y := by
  rw [cD_eq, cD_eq, ke_eq_count, ke_eq_count, h1, h2]

theorem eq_nil_of_counts (x : List Bool) (h1 : x.count false = 0) (h2 : x.count true = 0) :
    x = [] := by
  cases x with
  | nil => rfl
  | cons b x =>
    cases b
    · simp at h1
    · simp at h2

theorem cA_odd (w : List Bool) : cA w % 2 = 1 := by
  rw [cA_eq]
  obtain ⟨t, ht⟩ : Odd ((3 : ℤ) ^ pe w) := Odd.pow ⟨1, by norm_num⟩
  omega

theorem cB_odd (w : List Bool) (hw : w ≠ []) : cB w % 2 = 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w =>
    have h := cA_odd w
    cases b
    · rw [cB_cons_false]; omega
    · rw [cB_cons_true]; omega

theorem cB_nonneg (w : List Bool) : 0 ≤ cB w := by
  induction w with
  | nil => simp [cB]
  | cons b w ih =>
    have hA : 0 ≤ cA w := by rw [cA_eq]; positivity
    cases b
    · rw [cB_cons_false]; omega
    · rw [cB_cons_true]; omega

theorem dvd189 (w : List Bool) : 189 ∣ cB w := by
  induction w with
  | nil => simp [cB]
  | cons b w ih =>
    cases b
    · rw [cB_cons_false]; omega
    · rw [cB_cons_true]; omega

theorem dvd5 (w : List Bool) : 5 ∣ cB w - 4 * (cD w - cA w) := by
  induction w with
  | nil => simp [cB, cD, cA]
  | cons b w ih =>
    cases b
    · rw [cB_cons_false, cD_cons_false, cA_cons_false]; omega
    · rw [cB_cons_true, cD_cons_true, cA_cons_true]; omega

theorem dvd2048 (b : Bool) (w : List Bool) : 2048 ∣ 81 * cB (b :: w) - 7 * cA (b :: w) := by
  cases b
  · rw [cB_cons_false, cA_cons_false]; omega
  · rw [cB_cons_true, cA_cons_true]; omega

theorem combine (X Y A D : ℤ) (h1 : 189 ∣ X) (h2 : 189 ∣ Y) (h3 : 5 ∣ X - 4 * (D - A))
    (h4 : 5 ∣ Y - 4 * (D - A)) (h5 : 2048 ∣ 81 * X - 7 * A) (h6 : 2048 ∣ 81 * Y - 7 * A) :
    1935360 ∣ X - Y := by
  have d1 : (189 : ℤ) ∣ X - Y := dvd_sub h1 h2
  have d2 : (5 : ℤ) ∣ X - Y := by
    have h := dvd_sub h3 h4
    rwa [show X - 4 * (D - A) - (Y - 4 * (D - A)) = X - Y by ring] at h
  have d3 : (2048 : ℤ) ∣ X - Y := by
    have h := dvd_sub h5 h6
    rw [show 81 * X - 7 * A - (81 * Y - 7 * A) = 81 * (X - Y) by ring] at h
    exact (show IsCoprime (2048 : ℤ) 81 from ⟨-7, 177, by norm_num⟩).dvd_of_dvd_mul_left h
  have d12 : (189 * 5 : ℤ) ∣ X - Y := IsCoprime.mul_dvd ⟨-1, 38, by norm_num⟩ d1 d2
  have e : (1935360 : ℤ) = 189 * 5 * 2048 := by norm_num
  rw [e]
  exact IsCoprime.mul_dvd ⟨1361, -628, by norm_num⟩ d12 d3

/-- Equal-count native intercepts are congruent modulo `C = 35 · 2^11 · 3^3 = 1935360`. -/
theorem dvdC (x y : List Bool) (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) : 1935360 ∣ cB x - cB y := by
  have hA := cA_counts h1 h2
  have hD := cD_counts h1 h2
  have a1 := dvd189 x
  have a2 := dvd189 y
  have b1 := dvd5 x
  have b2 := dvd5 y
  rcases x with _ | ⟨b, x'⟩
  · rw [eq_nil_of_counts y (by simpa using h1.symm) (by simpa using h2.symm)]
    simp
  · rcases y with _ | ⟨b', y'⟩
    · exact absurd (eq_nil_of_counts _ (by simpa using h1) (by simpa using h2)) (by simp)
    · have c1 := dvd2048 b x'
      have c2 := dvd2048 b' y'
      exact combine _ _ (cA (b' :: y')) (cD (b' :: y')) a1 a2 (by rw [← hA, ← hD]; exact b1) b2
        (by rw [← hA]; exact c1) c2

theorem mixed_ne (x y : List Bool) (h1 : x.count false + 1 = y.count false)
    (h2 : x.count true = y.count true + 1) : cB (false :: x) ≠ cB (true :: y) := by
  have hA : cA (false :: x) = cA (true :: y) := cA_counts (by simp; omega) (by simp; omega)
  rw [cA_cons_false, cA_cons_true] at hA
  have hx : x ≠ [] := by
    rintro rfl
    simp at h2
  have ho := cB_odd x hx
  rw [cB_cons_false, cB_cons_true]
  omega

/-- Distinct words with the same letter counts have distinct intercepts. -/
theorem cB_inj (x : List Bool) : ∀ y : List Bool, x.count false = y.count false →
    x.count true = y.count true → x ≠ y → cB x ≠ cB y := by
  induction x with
  | nil =>
    intro y h1 h2 hne
    exact absurd (eq_nil_of_counts y (by simpa using h1.symm) (by simpa using h2.symm)).symm hne
  | cons b x ih =>
    intro y h1 h2 hne
    cases y with
    | nil =>
      exact absurd (eq_nil_of_counts _ (by simpa using h1) (by simpa using h2)) (by simp)
    | cons b' y =>
      cases b <;> cases b'
      · simp at h1 h2
        have hA := cA_counts h1 h2
        have hne' : x ≠ y := fun h => hne (by rw [h])
        have := ih y h1 h2 hne'
        rw [cB_cons_false, cB_cons_false]
        omega
      · simp at h1 h2
        exact mixed_ne x y (by omega) (by omega)
      · simp at h1 h2
        exact (mixed_ne y x (by omega) (by omega)).symm
      · simp at h1 h2
        have hA := cA_counts h1 h2
        have hne' : x ≠ y := fun h => hne (by rw [h])
        have := ih y h1 h2 hne'
        rw [cB_cons_true, cB_cons_true]
        omega

/-! ## The extreme-spread estimate -/

/-- Forward tracking: with `φ = F_w(0) + 189/139` (distance above the fixed point of `F₁`),
`φ ≤ (2187/2048)^U · L`, `L = 189/139 + 5103/6487 = 1935360/901693`, cleared of denominators. -/
theorem cB_upper (w : List Bool) :
    901693 * cB w + 1226043 * cD w ≤
        1935360 * (2187 : ℤ) ^ w.count false * 65536 ^ w.count true ∧
      cD w ≤ (2187 : ℤ) ^ w.count false * 65536 ^ w.count true := by
  induction w using List.reverseRecOn with
  | nil => norm_num [cB, cD]
  | append_singleton w b ih =>
    obtain ⟨h1, h2⟩ := ih
    have hP : 0 ≤ (2187 : ℤ) ^ w.count false * 65536 ^ w.count true := by positivity
    rw [cB_append, cD_append, List.count_append, List.count_append]
    cases b
    · have e1 : [false].count false = 1 := by simp
      have e2 : [false].count true = 0 := by simp
      have e3 : cA [false] = 2187 := rfl
      have e4 : cB [false] = 189 := rfl
      have e5 : cD [false] = 2048 := rfl
      rw [e1, e2, e3, e4, e5, add_zero, pow_succ]
      constructor <;> nlinarith
    · have e1 : [true].count false = 0 := by simp
      have e2 : [true].count true = 1 := by simp
      have e3 : cA [true] = 59049 := rfl
      have e4 : cB [true] = 5103 := rfl
      have e5 : cD [true] = 65536 := rfl
      rw [e1, e2, e3, e4, e5, add_zero, pow_succ]
      constructor <;> nlinarith

/-- The exact ceiling: `35 (2187/2048)^U ≤ 901693` for `U ≤ 154` (it fails at `U = 155`). -/
theorem ceiling (U : ℕ) (hU : U ≤ 154) : (35 : ℤ) * 2187 ^ U ≤ 901693 * 2048 ^ U := by
  have h0 : (35 : ℤ) * 2187 ^ 154 ≤ 901693 * 2048 ^ 154 := by norm_num
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hU
  rw [ht, pow_add, pow_add] at h0
  have hp : (2048 : ℤ) ^ t ≤ 2187 ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have hpos : (0 : ℤ) < 2048 ^ t := by positivity
  have hq : (0 : ℤ) ≤ 35 * 2187 ^ U := by positivity
  have h3 := mul_le_mul_of_nonneg_left hp hq
  have h4 : (35 : ℤ) * 2187 ^ U * 2048 ^ t ≤ 901693 * 2048 ^ U * 2048 ^ t := by linarith
  exact le_of_mul_le_mul_right h4 hpos

theorem ceiling_sharp : ¬ (35 : ℤ) * 2187 ^ 155 ≤ 901693 * 2048 ^ 155 := by norm_num

/-- A native block with `U ≤ 154` letters `1` has `35 B < C D`. -/
theorem block_bound (w : List Bool) (hU : w.count false ≤ 154) :
    35 * cB w < 1935360 * cD w := by
  obtain ⟨h1, -⟩ := cB_upper w
  have hD : cD w = (2048 : ℤ) ^ w.count false * 65536 ^ w.count true := by
    rw [cD_eq, ke_eq_count, pow_add, pow_mul, pow_mul]
    norm_num
  have hc := ceiling _ hU
  have hQ : (0 : ℤ) ≤ 65536 ^ w.count true := by positivity
  have h5 := mul_le_mul_of_nonneg_right hc hQ
  have hDpos := cD_pos w
  nlinarith

/-! ## Main theorem -/

open CarrySpreadAbstract in
/-- **Native carry-spread ceiling.** Blocks with common letter counts `(U, V)`, `U ≤ 154`, and
positive defect `3^(7U+10V) < 2^(11U+16V)`, not all equal: their concatenation (in any order and
any number) has no integer fixed point. -/
theorem native_spread_no_fixed_point (U V : ℕ) (hU : U ≤ 154)
    (hstrict : 3 ^ (7 * U + 10 * V) < 2 ^ (11 * U + 16 * V))
    (bs : List (List Bool)) (hcnt : ∀ x ∈ bs, x.count false = U ∧ x.count true = V)
    (hne : ∃ x ∈ bs, ∃ y ∈ bs, x ≠ y) :
    ¬ ∃ z : ℤ, wordMap bs.flatten (z : ℚ) = z := by
  rintro hfix
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hne
  have hUV : 0 < U + V := by
    rcases Nat.eq_zero_or_pos (U + V) with h | h
    · have hU0 : U = 0 := by omega
      have hV0 : V = 0 := by omega
      subst hU0 hV0
      norm_num at hstrict
    · exact h
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℤ, A₀ = 3 ^ (7 * U + 10 * V) := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℤ, D₀ = 2 ^ (11 * U + 16 * V) := ⟨_, rfl⟩
  have hL : ∀ x ∈ bs, cA x = A₀ ∧ cD x = D₀ := by
    intro x hx
    obtain ⟨h1, h2⟩ := hcnt x hx
    exact ⟨by rw [cA_eq, pe_eq_count, h1, h2, hA₀], by rw [cD_eq, ke_eq_count, h1, h2, hD₀]⟩
  have hApos : 0 < A₀ := by rw [hA₀]; positivity
  have hAD : A₀ < D₀ := by rw [hA₀, hD₀]; exact_mod_cast hstrict
  have hcop : IsCoprime A₀ D₀ := by
    rw [hA₀, hD₀]
    exact (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow
  -- closing condition of the concatenation
  obtain ⟨f1, f2, f3⟩ := flatten_data A₀ D₀ bs hL
  rw [exists_int_fixed_iff] at hfix
  have hflat : bs.flatten ≠ [] := by
    intro h
    rw [List.flatten_eq_nil_iff] at h
    have := h x₀ hx₀
    obtain ⟨h1, h2⟩ := hcnt x₀ hx₀
    rw [this] at h1 h2
    simp at h1 h2
    omega
  have hc2 := (delta_coprime hflat 11).1
  have hc3 := (delta_coprime hflat 3).2
  unfold Closes at hfix
  rw [f1, f2, f3] at hfix
  rw [f1, f2] at hc2 hc3
  obtain ⟨S, hS⟩ : ∃ S, S = H A₀ D₀ (bs.map fun _ => (1 : ℤ)) := ⟨_, rfl⟩
  have hgeom : D₀ ^ bs.length - A₀ ^ bs.length = (D₀ - A₀) * S := by
    rw [hS, H_ones, geom]
  rw [hgeom] at hfix hc2 hc3
  have hSB : S ∣ H A₀ D₀ (bs.map cB) := (dvd_mul_left S _).trans hfix
  have hcopS : IsCoprime S 55296 := by
    have e : (55296 : ℤ) = 2 ^ 11 * 3 ^ 3 := by norm_num
    rw [e]
    exact IsCoprime.mul_right hc2.of_mul_left_right hc3.of_mul_left_right
  -- normalized digits
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = cB x₀ := ⟨_, rfl⟩
  have hdigit : ∀ x ∈ bs, 55296 * (35 * ((cB x - B₀) / 1935360)) = cB x - B₀ := by
    intro x hx
    obtain ⟨h1, h2⟩ := hcnt x hx
    obtain ⟨g1, g2⟩ := hcnt x₀ hx₀
    have hC : 1935360 ∣ cB x - B₀ := by
      rw [hB₀]
      exact dvdC x x₀ (by rw [h1, g1]) (by rw [h2, g2])
    omega
  have haff := H_affine A₀ D₀ 55296 B₀ (fun x => 35 * ((cB x - B₀) / 1935360)) cB bs hdigit
  rw [← hS] at haff
  have hSd : S ∣ H A₀ D₀ (bs.map fun x => 35 * ((cB x - B₀) / 1935360)) := by
    apply hcopS.dvd_of_dvd_mul_left
    rw [haff]
    exact dvd_sub hSB (dvd_mul_left S B₀)
  -- apply the abstract carry-spread inequality
  have key := carry_spread A₀ D₀ (bs.map fun x => 35 * ((cB x - B₀) / 1935360))
    (-(35 * B₀ / 1935360)) (D₀ - 35 * B₀ / 1935360 - 1) hApos hAD hcop
    (by rw [List.length_map]; exact two_le_length bs x₀ y₀ hx₀ hy₀ hxy₀)
    (by
      obtain ⟨h1, h2⟩ := hcnt x₀ hx₀
      obtain ⟨g1, g2⟩ := hcnt y₀ hy₀
      have hB := cB_inj x₀ y₀ (by rw [h1, g1]) (by rw [h2, g2]) hxy₀
      have d1 := hdigit x₀ hx₀
      have d2 := hdigit y₀ hy₀
      refine ⟨_, List.mem_map_of_mem hx₀, _, List.mem_map_of_mem hy₀, ?_⟩
      intro h
      apply hB
      have h' : 35 * ((cB x₀ - B₀) / 1935360) = 35 * ((cB y₀ - B₀) / 1935360) := h
      omega)
    (by
      intro d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      have d1 := hdigit x hx
      have n1 := cB_nonneg x
      omega)
    (by
      intro d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      have d1 := hdigit x hx
      have hb := block_bound x (by rw [(hcnt x hx).1]; exact hU)
      rw [(hL x hx).2] at hb
      omega)
    (by
      rw [← H_getD, List.length_map, ← H_ones, ← hS]
      exact hSd)
  omega

/-- Non-vacuity: the hypotheses hold for the blocks `12`, `21` (`U = V = 1`). -/
theorem native_spread_example :
    (1 : ℕ) ≤ 154 ∧ 3 ^ (7 * 1 + 10 * 1) < 2 ^ (11 * 1 + 16 * 1) ∧
    (∀ x ∈ [[false, true], [true, false]], x.count false = 1 ∧ x.count true = 1) ∧
    (∃ x ∈ [[false, true], [true, false]], ∃ y ∈ [[false, true], [true, false]], x ≠ y) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨by simp, by simp⟩
  · exact ⟨[false, true], List.mem_cons_self, [true, false], by simp, by simp⟩

/-- The resulting exclusion: `1221` (blocks `12`, `21`) has no integer fixed point. -/
theorem native_spread_exclusion_example :
    ¬ ∃ z : ℤ, wordMap [[false, true], [true, false]].flatten (z : ℚ) = z := by
  obtain ⟨hU, hs, hc, hn⟩ := native_spread_example
  exact native_spread_no_fixed_point 1 1 hU hs _ hc hn

end FrozenGapNativeSpread

open BalancedFrozenGap in
theorem solution (U V : ℕ) (hU : U ≤ 154)
    (hstrict : 3 ^ (7 * U + 10 * V) < 2 ^ (11 * U + 16 * V))
    (bs : List (List Bool)) (hcnt : ∀ x ∈ bs, x.count false = U ∧ x.count true = V)
    (hne : ∃ x ∈ bs, ∃ y ∈ bs, x ≠ y) :
    ¬ ∃ z : ℤ, wordMap bs.flatten (z : ℚ) = z :=
  FrozenGapNativeSpread.native_spread_no_fixed_point U V hU hstrict bs hcnt hne
