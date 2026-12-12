-- Prove2me | solution 1 for syracuse_primitive_word_low_windows
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T02:16:11.620924+00:00
-- url     : https://prove2.me/submissions/5076d49f-ae8c-490b-af4a-29c21f9c8334

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_4e.hex_77.Thm_CollatzPade_log_two_log_three_separation

/-!
# One-sided bounds for the period of a Syracuse word

The logarithms are enclosed by Taylor sums with a proved remainder. For two
neighboring rationals the determinant identity controls every integer pair
between the prescribed period bounds, including nonprimitive multiples.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the natural logarithm of two. -/
lemma log_two_bounds :
    (0.69314718055994530941 : ℝ) < Real.log 2 ∧
    Real.log 2 < 0.69314718055994530942 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 3 : ℝ)) (by norm_num) 24
  have ha : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The corresponding enclosure of the natural logarithm of three. -/
lemma log_three_bounds :
    (1.09861228866810969139 : ℝ) < Real.log 3 ∧
    Real.log 3 < 1.09861228866810969140 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 2 : ℝ)) (by norm_num) 36
  have ha : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Logarithmic excess of the dyadic denominator over the ternary numerator. -/
noncomputable def excess (H p : ℕ) : ℝ :=
  (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3

/-- Two adjacent fractions of determinant one bound all positive excesses below
the sum of their denominators. -/
lemma excess_lower_of_neighbors (a b c d H p : ℕ)
    (hb : 0 < b) (hc : c * b = a * d + 1)
    (ha : excess a b < 0) (hd : 0 < excess c d)
    (hp : p < b + d) (hpos : 0 < excess H p) :
    excess c d ≤ excess H p := by
  let A : ℤ := (H : ℤ) * b - (a : ℤ) * p
  let B : ℤ := (c : ℤ) * p - (d : ℤ) * H
  have hdetZ : (c : ℤ) * b = (a : ℤ) * d + 1 := by exact_mod_cast hc
  have hu : (c : ℤ) * b - (a : ℤ) * d = 1 := by linarith only [hdetZ]
  have hj : (p : ℤ) = B * b + A * d := by
    calc
      (p : ℤ) = (p : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hi : (H : ℤ) = B * a + A * c := by
    calc
      (H : ℤ) = (H : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hAR : (A : ℝ) = (H : ℝ) * b - (a : ℝ) * p := by
    dsimp [A]
    push_cast
    rfl
  have hArewrite : (A : ℝ) * Real.log 2 =
      (b : ℝ) * excess H p + (p : ℝ) * (-excess a b) := by
    rw [hAR]
    unfold excess
    ring
  have habR : (0 : ℝ) < b := by exact_mod_cast hb
  have hppR : (0 : ℝ) ≤ p := by positivity
  have hlg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAr_pos : (0 : ℝ) < A := by
    by_contra hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hlg.le
    rw [hArewrite] at hz
    exact (not_lt_of_ge hz)
      (add_pos_of_pos_of_nonneg (mul_pos habR hpos) (mul_nonneg hppR (neg_pos.mpr ha).le))
  have hApos : (0 : ℤ) < A := by exact_mod_cast hAr_pos
  have hAone : (1 : ℤ) ≤ A := by omega
  have hAd : (d : ℤ) ≤ A * d := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hAone (show (0 : ℤ) ≤ d by positivity)
  have hBnonpos : B ≤ 0 := by
    by_contra hn
    have hBpos : 0 < B := lt_of_not_ge hn
    have hBone : (1 : ℤ) ≤ B := by omega
    have hBb : (b : ℤ) ≤ B * b := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hBone (show (0 : ℤ) ≤ b by positivity)
    have hq := add_le_add hBb hAd
    rw [← hj] at hq
    have hpr : (p : ℤ) < (b : ℤ) + d := by exact_mod_cast hp
    exact (not_lt_of_ge hq) hpr
  have hjR : (p : ℝ) = (B : ℝ) * b + (A : ℝ) * d := by exact_mod_cast hj
  have hiR : (H : ℝ) = (B : ℝ) * a + (A : ℝ) * c := by exact_mod_cast hi
  have hform : excess H p =
      (A : ℝ) * excess c d + (B : ℝ) * excess a b := by
    unfold excess
    rw [hjR, hiR]
    ring
  have hAoneR : (1 : ℝ) ≤ A := by exact_mod_cast hAone
  have hBnonposR : (B : ℝ) ≤ 0 := by exact_mod_cast hBnonpos
  have hfirst : excess c d ≤ (A : ℝ) * excess c d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAoneR hd.le
  have hBterm := mul_nonneg_of_nonpos_of_nonpos hBnonposR ha.le
  rw [hform]
  exact hfirst.trans (le_add_of_nonneg_right hBterm)

/-- A period below the stated threshold has an explicit lower bound on its excess.
The two integer vectors need only straddle the logarithmic slope. -/
lemma excess_above {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hc : c * b = a * d + 1)
    (hp : p < b + d) (t : ℝ) (ht : 0 < t)
    (ha : (a : ℝ) * 0.69314718055994530942 < (b : ℝ) * 1.09861228866810969139)
    (hd : t < (c : ℝ) * 0.69314718055994530941 - (d : ℝ) * 1.09861228866810969140) :
    t < excess H p := by
  obtain ⟨l, u⟩ := log_two_bounds
  obtain ⟨m, v⟩ := log_three_bounds
  have ha' : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))))
  have hd' : t < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg _)))
  exact hd'.trans_le (excess_lower_of_neighbors a b c d H p hb hc ha' (ht.trans hd') hp hpos)

/-- After the first refinement, even the smallest possible excess forces a low entry. -/
lemma excess_second {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 10590737) :
    1 / 16000000 < excess H p := by
  exact excess_above hpos 16785921 10590737 301994 190537 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below period 190537 the accumulated reciprocals must support several low entries. -/
lemma excess_short {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 190537) :
    1 / 280000 < excess H p := by
  exact excess_above hpos 176251 111202 125743 79335 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Even 25 entries at the baseline cannot supply this much excess. -/
lemma excess_small {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 79335) :
    25 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 75235 47468 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below the previous convergent even thirty baseline reciprocals are insufficient. -/
lemma excess_tiny {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 47468) :
    30 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 24727 15601 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Logarithmic excess at larger period scales

Two ratios close to one give short Taylor enclosures with narrow error bounds.
The enclosing pairs of rational slopes then bound positive excess at each scale.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the logarithm of `256/243`. -/
private theorem log_ratio_two_three :
    (0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689 : ℝ) <
      Real.log (256 / 243) ∧
    Real.log (256 / 243) < 0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902690 := by
  have h := Real.sum_range_sub_log_div_le (x := (13 / 499 : ℝ)) (by norm_num) 31
  have harg : (1 + (13 / 499 : ℝ)) / (1 - 13 / 499) = 256 / 243 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 499)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A rational enclosure of the logarithm of `531441/524288`. -/
private theorem log_ratio_three_two :
    (0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832830 : ℝ) <
      Real.log (531441 / 524288) ∧
    Real.log (531441 / 524288) < 0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832831 := by
  have h := Real.sum_range_sub_log_div_le (x := (7153 / 1055729 : ℝ)) (by norm_num) 23
  have harg : (1 + (7153 / 1055729 : ℝ)) / (1 - 7153 / 1055729) = 531441 / 524288 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 7153 / 1055729)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Combine two logarithms of ratios to enclose the logarithms of two and three. -/
private theorem log_bounds_refined :
    ((0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997) ∧
    ((1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) := by
  have hB : Real.log (256 / 243) = 8 * Real.log 2 - 5 * Real.log 3 := by
    rw [show (256 : ℝ) / 243 = (2 : ℝ)^8 / 3^5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hC : Real.log (531441 / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) / 524288 = (3 : ℝ)^12 / 2^19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨hBlo, hBhi⟩ := log_ratio_two_three
  obtain ⟨hClo, hChi⟩ := log_ratio_three_two
  constructor
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩

/-- An adjacent pair of slopes gives a uniform lower bound using the refined logarithm intervals. -/
private theorem excess_above_refined {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hdet : c * b = a * d + 1)
    (hp : p < b + d) (bound : ℝ) (hbound : 0 < bound)
    (ha : (a : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997 <
      (b : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813)
    (hd : bound < (c : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 -
      (d : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) :
    bound < excess H p := by
  obtain ⟨⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩ := log_bounds_refined
  have hneg : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u₂.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left l₃.le (Nat.cast_nonneg _))))
  have hlarge : bound < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l₂.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left u₃.le (Nat.cast_nonneg _)))
  exact hlarge.trans_le (excess_lower_of_neighbors a b c d H p hb hdet hneg
    (hbound.trans hlarge) hp hpos)

/-- Positive excess for periods below `2^147` is greater than `2⁻¹⁵⁰`. -/
theorem excess_wide {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 147) :
    (1 : ℝ) / 2 ^ 150 < excess H p := by
  exact excess_above_refined hpos 400150092122719341414742538102872703744992097
    252466599014583305866715048411999465710443694 49640751450516424688384944890954638315952916
    31319827079776296150692564373472726097745399 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^69` is greater than `2⁻⁷⁵`. -/
theorem excess_medium {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 69) :
    (1 : ℝ) / 2 ^ 75 < excess H p := by
  exact excess_above_refined hpos 12261796429850908150604 7736332199829210068325
    325919355854421968365 205632218873398596256 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^39` is greater than `2⁻⁴¹`. -/
theorem excess_close {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 39) :
    (1 : ℝ) / 2 ^ 41 < excess H p := by
  exact excess_above_refined hpos 1193652440098 753110839881 217976794617 137528045312
    (by decide) (by decide) (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Bounds on the dyadic gap

A lower bound on the logarithmic excess bounds the ratio of the dyadic
denominator to the gap between the dyadic and ternary powers.
-/

namespace SyracuseFactors

/-- An excess above `1 / M` bounds the dyadic power by `M + 1` times the gap. -/
private theorem power_le_of_excess (H p M : ℕ) (hg : 3 ^ p < 2 ^ H) (hM : 0 < M)
    (hsep : (1 : ℝ) / (M : ℝ) < SyracuseCapacity.excess H p) :
    2 ^ H ≤ (M + 1) * (2 ^ H - 3 ^ p) := by
  have htwo : (0 : ℝ) < 2 ^ H := by positivity
  have hthree : (0 : ℝ) < 3 ^ p := by positivity
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : Real.log ((2 : ℝ) ^ H / 3 ^ p) = SyracuseCapacity.excess H p := by
    rw [SyracuseCapacity.excess, Real.log_div htwo.ne' hthree.ne', Real.log_pow, Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos (div_pos htwo hthree)
  rw [hlog] at hle
  have hratio : (1 : ℝ) / M < ((2 : ℝ) ^ H - 3 ^ p) / 3 ^ p := by
    rw [sub_div, div_self hthree.ne']
    exact hsep.trans_le hle
  have hreal : (3 : ℝ) ^ p < ((2 : ℝ) ^ H - 3 ^ p) * (M : ℝ) := by
    simpa only [one_mul] using (div_lt_div_iff₀ hMReal hthree).mp hratio
  have hcast : ((3 ^ p : ℕ) : ℝ) ≤ ((M * (2 ^ H - 3 ^ p) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hg.le, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      hreal.le
  have hnat : 3 ^ p ≤ M * (2 ^ H - 3 ^ p) := by exact_mod_cast hcast
  calc
    2 ^ H = (2 ^ H - 3 ^ p) + 3 ^ p := (Nat.sub_add_cancel hg.le).symm
    _ ≤ (2 ^ H - 3 ^ p) + M * (2 ^ H - 3 ^ p) := Nat.add_le_add_left hnat _
    _ = (M + 1) * (2 ^ H - 3 ^ p) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Bound the dyadic power in terms of the gap, using sharper bounds at small periods. -/
theorem dyadic_gap (H p : ℕ) (hp : 0 < p) (hg : 3 ^ p < 2 ^ H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    (p < 2 ^ 23 → 2 ^ H ≤ 2 ^ 24 * (2 ^ H - 3 ^ p)) ∧
    (p < 2 ^ 39 → 2 ^ H ≤ 2 ^ 42 * (2 ^ H - 3 ^ p)) ∧
    2 ^ H ≤ (2 ^ 101 * p ^ 75) * (2 ^ H - 3 ^ p) := by
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < SyracuseCapacity.excess H p :=
    (by positivity : 0 < 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75)).trans hsep
  refine ⟨?_, ?_, ?_⟩
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_second hpos (hsmall.trans_le (by decide))
    have h := power_le_of_excess H p 16000000 hg (by decide)
      (by simpa only [Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 16000000 + 1 ≤ 2 ^ 24))
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_close hpos hsmall
    have h := power_le_of_excess H p (2 ^ 41) hg (by positivity)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 41 + 1 ≤ 2 ^ 42))
  · have hM : 0 < (2 : ℕ) ^ 100 * p ^ 75 := by positivity
    have h := power_le_of_excess H p (2 ^ 100 * p ^ 75) hg hM
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsep)
    have hfactor : 2 ^ 100 * p ^ 75 + 1 ≤ 2 ^ 101 * p ^ 75 := by
      calc
        _ ≤ (2 : ℕ) ^ 100 * p ^ 75 + 2 ^ 100 * p ^ 75 := Nat.add_le_add_left hM _
        _ = _ := by rw [show (2 : ℕ) ^ 101 = 2 ^ 100 + 2 ^ 100 by rw [pow_succ, mul_two],
          Nat.add_mul]
    exact h.trans (Nat.mul_le_mul_right _ hfactor)

end SyracuseFactors

/-!
# A height bound from the discrepancy of a cyclic word

Scale each term in the affine constant by three. The upper prefix
discrepancy then controls every scaled term by the same power of two.
All exponent comparisons use only natural numbers.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- Raising to the period converts a bound on prefix sums into a bound on powers. -/
lemma prefix_powers {p H k s L : ℕ} (hp : 0 < p) (hg : 3^p < 2^H)
    (hk : k ≤ p) (hs : p*s ≤ k*H + p*L) :
    2^s * 3^(p-k) ≤ 2^(H+L) := by
  have hcancel : H * (p-k) + k * H = H*p := by
    rw [mul_comm k H, ← mul_add, Nat.sub_add_cancel hk]
  have he : s*p + H*(p-k) ≤ (H+L)*p := by
    rw [mul_comm s p, add_mul, mul_comm L p]
    omega
  have hpow : (2^s * 3^(p-k))^p ≤ (2^(H+L))^p := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (p-k) p, pow_mul 3]
    calc
      _ ≤ 2^(s*p) * (2^H)^(p-k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg.le _)
      _ = 2^(s*p + H*(p-k)) := by rw [pow_add, pow_mul 2 H]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  by_contra! h
  exact (Nat.pow_lt_pow_left h hp.ne').not_ge hpow

/-- Multiply by an arbitrary initial dyadic scale to run the induction on suffixes. -/
private lemma scaled_constant (u : List ℕ) (z B : ℕ)
    (h : ∀ k < u.length, z * 2^(u.take k).sum * 3^(u.length-k) ≤ B) :
    3*z*syracuseAffineConstant u ≤ u.length * B := by
  induction u generalizing z with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    have hh := h 0 (by simp)
    simp only [List.take_zero, List.sum_nil, pow_zero, mul_one, Nat.sub_zero,
      List.length_cons, pow_succ] at hh
    have htail := ih (z * 2^a) (by
      intro k hk
      have hk' := h (k+1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)
      simpa only [List.take_succ_cons, List.sum_cons, List.length_cons,
        Nat.add_sub_add_right, pow_add, mul_assoc] using hk')
    rw [syracuseAffineConstant, List.length_cons]
    calc
      _ = z*(3^u.length*3) + 3*(z*2^a)*syracuseAffineConstant u := by ring
      _ ≤ B + u.length*B := Nat.add_le_add hh htail
      _ = _ := by ring

/-- Every prefix controlled by the same discrepancy gives a uniform affine bound. -/
theorem affine_cap (u : List ℕ) (L : ℕ)
    (hg : 3^u.length < 2^u.sum)
    (h : ∀ k < u.length, u.length * (u.take k).sum ≤ k * u.sum + u.length * L) :
    3 * syracuseAffineConstant u ≤ u.length * 2^(u.sum + L) := by
  have hp : 0 < u.length := List.length_pos_iff.mpr (by
    intro he
    simp [he] at hg)
  have hb := scaled_constant u 1 (2^(u.sum+L)) (by
    intro k hk
    rw [one_mul]
    exact prefix_powers hp hg hk.le (h k hk))
  rwa [mul_one] at hb

end SyracuseFactors

/-!
# Scores for factors of a mechanical word

Prefix sums in a factor differ from the zero-phase prefix sums by binary
carries. Each carry is monotone in the phase, so their sum distinguishes
the carry vectors and hence the factors.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The lower mechanical word of slope `H / p`, indexed from zero. -/
def mechanicalLetter (p H i : ℕ) : ℕ := (i + 1) * H / p - i * H / p

/-- The extra unit in the prefix quotient at the given phase. -/
private def prefixCarry (p H phase s : ℕ) : ℕ := (phase + (s * H) % p) / p

/-- The number of prefixes of length at most `t` that carry at the start `i`. -/
def mechanicalScore (p H t i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range t, prefixCarry p H ((i * H) % p) (k + 1)

/-- At a phase strictly below the denominator a prefix can carry at most once. -/
private theorem prefixCarry_le_one {p H phase s : ℕ} (hp : 0 < p) (hr : phase < p) :
    prefixCarry p H phase s ≤ 1 := by
  unfold prefixCarry
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  have hs := Nat.mod_lt (s * H) hp
  omega

/-- There are at most `t + 1` possible scores for length-`t` factors. -/
theorem mechanicalScore_le (p H t i : ℕ) (hp : 0 < p) : mechanicalScore p H t i ≤ t := by
  calc
    _ ≤ ∑ _k ∈ Finset.range t, (1 : ℕ) :=
      Finset.sum_le_sum (fun _ _ => prefixCarry_le_one hp (Nat.mod_lt _ hp))
    _ = _ := by simp

/-- The floor of a sum splits into the two floors and their carry. -/
private theorem prefix_quotient {p : ℕ} (hp : 0 < p) (H i s : ℕ) :
    (i + s) * H / p = i * H / p + s * H / p + prefixCarry p H ((i * H) % p) s := by
  have hsplit : (i + s) * H =
      (i * H % p + s * H % p) + p * (i * H / p + s * H / p) := by
    calc
      (i + s) * H = i * H + s * H := by ring
      _ = (i * H % p + p * (i * H / p)) + (s * H % p + p * (s * H / p)) :=
        congrArg₂ (· + ·) (Nat.mod_add_div (i * H) p).symm (Nat.mod_add_div (s * H) p).symm
      _ = _ := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hp]
  unfold prefixCarry
  ac_rfl

/-- Equal sums of pointwise ordered carries imply equality at every coordinate. -/
private theorem prefixCarry_eq_of_order {p H t r u : ℕ} (hphase : r ≤ u)
    (hscore : (∑ k ∈ Finset.range t, prefixCarry p H r (k + 1)) =
      ∑ k ∈ Finset.range t, prefixCarry p H u (k + 1)) {k : ℕ} (hk : k < t) :
    prefixCarry p H r (k + 1) = prefixCarry p H u (k + 1) := by
  have hle (a : ℕ) : prefixCarry p H r (a + 1) ≤ prefixCarry p H u (a + 1) :=
    Nat.div_le_div_right (Nat.add_le_add_right hphase _)
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun a _ => hle a)
    ⟨k, Finset.mem_range.mpr hk, lt_of_le_of_ne (hle k) hne⟩
  exact (ne_of_lt hlt) hscore

/-- Equal scores identify every mechanical letter in the two factors. -/
theorem mechanicalLetter_eq_of_score {p H t i j : ℕ} (hp : 0 < p)
    (hscore : mechanicalScore p H t i = mechanicalScore p H t j) {k : ℕ} (hk : k < t) :
    mechanicalLetter p H (i + k) = mechanicalLetter p H (j + k) := by
  let r := (i * H) % p
  let u := (j * H) % p
  have heq (s : ℕ) (hs : s ≤ t) : prefixCarry p H r s = prefixCarry p H u s := by
    cases s with
    | zero =>
      have hr : r < p := Nat.mod_lt _ hp
      have hu : u < p := Nat.mod_lt _ hp
      simp only [prefixCarry, zero_mul, Nat.zero_mod, Nat.add_zero,
        Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hu]
    | succ s =>
      rcases le_total r u with hru | hur
      · exact prefixCarry_eq_of_order hru hscore (by omega)
      · exact (prefixCarry_eq_of_order hur hscore.symm (by omega)).symm
  have hkcarry := heq k hk.le
  have hscarry := heq (k + 1) (Nat.succ_le_of_lt hk)
  unfold mechanicalLetter
  rw [Nat.add_assoc, Nat.add_assoc, prefix_quotient hp H i (k + 1), prefix_quotient hp H i k,
    prefix_quotient hp H j (k + 1), prefix_quotient hp H j k]
  change i * H / p + (k + 1) * H / p + prefixCarry p H r (k + 1) -
      (i * H / p + k * H / p + prefixCarry p H r k) =
    j * H / p + (k + 1) * H / p + prefixCarry p H u (k + 1) -
      (j * H / p + k * H / p + prefixCarry p H u k)
  rw [hkcarry, hscarry]
  omega

end SyracuseFactors

/-!
# Prefix discrepancy of an edited mechanical word

The shortfall on the complementary arc is bounded by the number of edited
letters because the reference letters are at most two and the actual letters
are positive. Subtracting the complementary bound controls the prefix.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The number of positions different from the mechanical word of the same mean. -/
def edits (w : List ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i =>
    w.getD i 0 ≠ (i + 1) * w.sum / w.length - i * w.sum / w.length)).card

/-- A letter of the word, extended periodically over the natural cut indices. -/
private def cyclicLetter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- The sum of `k` consecutive actual letters starting at cut `i`. -/
private def arcSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, cyclicLetter w (i + j)

/-- Indexing every position gives the sum of a list. -/
private theorem list_sum_eq_index_sum (w : List ℕ) :
    w.sum = ∑ j ∈ Finset.range w.length, w.getD j 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- The periodic sum agrees with the corresponding prefix of the rotated word. -/
private theorem arcSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : arcSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  unfold arcSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [cyclicLetter, List.getElem_rotate, Nat.add_comm j i,
    List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Reducing a mechanical index modulo its denominator leaves the letter unchanged. -/
private theorem mechanicalLetter_mod {p : ℕ} (hp : 0 < p) (H i : ℕ) :
    mechanicalLetter p H i = mechanicalLetter p H (i % p) := by
  let r := i % p
  let q := i / p
  have hsplit : i = r + p * q := (Nat.mod_add_div i p).symm
  have hquot (s : ℕ) : (s + p * q) * H / p = s * H / p + q * H := by
    rw [show (s + p * q) * H = s * H + p * (q * H) by ring, Nat.add_mul_div_left _ _ hp]
  unfold mechanicalLetter
  conv_lhs => rw [hsplit]
  rw [show r + p * q + 1 = (r + 1) + p * q by omega, hquot, hquot]
  change (r + 1) * H / p + q * H - (r * H / p + q * H) = (r + 1) * H / p - r * H / p
  omega

/-- A mechanical letter is at most two when the mean is less than two. -/
private theorem mechanicalLetter_le_two {p H : ℕ} (hp : 0 < p) (hmean : H < 2 * p) (i : ℕ) :
    mechanicalLetter p H i ≤ 2 := by
  have hi := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (i * H / p))
  have hbound : (i + 1) * H < (i * H / p + 3) * p := by
    calc
      _ = i * H + H := by ring
      _ < (i * H / p + 1) * p + 2 * p := Nat.add_lt_add hi hmean
      _ = _ := by ring
  have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr hbound
  unfold mechanicalLetter
  omega

/-- Mechanical letters telescope to the increment of the cumulative quotient. -/
private theorem sum_mechanicalLetter (p H i k : ℕ) :
    (∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) = (i + k) * H / p - i * H / p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold mechanicalLetter
    rw [Nat.add_assoc]
    have h₁ : i * H / p ≤ (i + k) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    have h₂ : (i + k) * H / p ≤ (i + (k + 1)) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    omega

/-- A mechanical arc, increased by one, dominates its length times the mean. -/
private theorem mul_length_le_mechanical {p : ℕ} (hp : 0 < p) (H i k : ℕ) :
    k * H ≤ p * ((∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) + 1) := by
  rw [sum_mechanicalLetter]
  have h₁ : i * H / p + k * H / p ≤ (i + k) * H / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [add_mul, add_mul i k H]
    exact add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h₂ : k * H < (k * H / p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (k * H / p))
  calc
    _ ≤ (k * H / p + 1) * p := h₂.le
    _ ≤ ((i + k) * H / p - i * H / p + 1) * p := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_comm _ _

/-- The indicator that an original index is an edited position. -/
private def editIndicator (w : List ℕ) (r : ℕ) : ℕ :=
  if w.getD r 0 ≠ mechanicalLetter w.length w.sum r then 1 else 0

/-- A cyclic arc of length at most one lap encounters at most `edits w` edits. -/
private theorem sum_editIndicator_le {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) :
    (∑ j ∈ Finset.range k, editIndicator w ((i + j) % w.length)) ≤ edits w := by
  unfold editIndicator edits
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (i + j) % w.length)
  · intro j hj
    have hbad := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), hbad⟩
  · intro a ha b hb he
    have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).trans_le hk
    have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).trans_le hk
    have hmod : Nat.ModEq w.length (a + i) (b + i) := by
      change (a + i) % w.length = (b + i) % w.length
      rwa [add_comm a i, add_comm b i]
    have hc := Nat.ModEq.add_right_cancel' i hmod
    change a % w.length = b % w.length at hc
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hc

/-- An actual positive letter falls short of its reference by at most one edit. -/
private theorem mechanicalLetter_le_with_edit {w : List ℕ} (hp : 0 < w.length)
    (hpositive : ∀ a ∈ w, 0 < a) (hmean : w.sum < 2 * w.length) (i : ℕ) :
    mechanicalLetter w.length w.sum i ≤ cyclicLetter w i + editIndicator w (i % w.length) := by
  let r := i % w.length
  rw [mechanicalLetter_mod hp w.sum i]
  change mechanicalLetter w.length w.sum r ≤ w.getD r 0 + editIndicator w r
  have hr : r < w.length := Nat.mod_lt _ hp
  have ha : 0 < w.getD r 0 := hpositive _ (by
    rw [List.getD_eq_getElem w 0 hr]
    exact List.getElem_mem hr)
  unfold editIndicator
  by_cases he : w.getD r 0 = mechanicalLetter w.length w.sum r
  · rw [if_neg (not_not_intro he), add_zero, he]
  · rw [if_pos he]
    exact (mechanicalLetter_le_two hp hmean r).trans (by omega)

/-- The complementary arc controls the excess of an edited prefix over the mean. -/
theorem edit_prefix_bound (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hmean : w.sum < 2 * w.length) (i k : ℕ) (hk : k ≤ w.length) :
    w.length * ((w.rotate i).take k).sum ≤ k * w.sum + w.length * (edits w + 1) := by
  have hp : 0 < w.length := by omega
  let m := w.length - k
  have hm : m ≤ w.length := Nat.sub_le _ _
  have hlen : k + m = w.length := Nat.add_sub_of_le hk
  have hwhole : arcSum w i w.length = w.sum := by
    rw [arcSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
    exact (List.rotate_perm w i).sum_eq
  have harcs : arcSum w i k + arcSum w (i + k) m = w.sum := by
    rw [← hwhole, ← hlen]
    unfold arcSum
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]
  have hmech : (∑ j ∈ Finset.range m, mechanicalLetter w.length w.sum (i + k + j)) ≤
      arcSum w (i + k) m + edits w := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (cyclicLetter w (i + k + j) +
          editIndicator w ((i + k + j) % w.length)) :=
        Finset.sum_le_sum (fun j _ => mechanicalLetter_le_with_edit hp hpositive hmean (i + k + j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left (sum_editIndicator_le hp (i + k) hm) _
  have hlower : m * w.sum ≤ w.length * (arcSum w (i + k) m + edits w + 1) :=
    (mul_length_le_mechanical hp w.sum (i + k) m).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hmech))
  have hbound : w.length * arcSum w i k + w.length * arcSum w (i + k) m ≤
      (k * w.sum + w.length * (edits w + 1)) + w.length * arcSum w (i + k) m := by
    calc
      _ = w.length * w.sum := by rw [← mul_add, harcs]
      _ = k * w.sum + m * w.sum := by rw [← add_mul, hlen]
      _ ≤ k * w.sum + w.length * (arcSum w (i + k) m + edits w + 1) := Nat.add_le_add_left hlower _
      _ = _ := by ring
  rw [← arcSum_eq_take hp i hk]
  exact Nat.add_le_add_iff_right.mp hbound

end SyracuseFactors

/-!
# Balance and the mechanical rotation

A maximum of the centered prefix walk gives a rotation whose prefixes lie
below the mean. If equal-length factors differ by at most one, conservation
of their sums identifies these prefixes with the lower mechanical word.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The sum of a window read in the periodic extension of the word. -/
private def windowSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, w.getD ((i + j) % w.length) 0

/-- The sum of a list agrees with the sum over its valid positions. -/
private theorem sum_indexed_letters (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- A window no longer than a period is the corresponding rotated prefix. -/
private theorem windowSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : windowSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [sum_indexed_letters, hlen]
  unfold windowSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [List.getElem_rotate, Nat.add_comm j i, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Every full-period window has the original letter sum. -/
private theorem windowSum_full {w : List ℕ} (hp : 0 < w.length) (i : ℕ) :
    windowSum w i w.length = w.sum := by
  rw [windowSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
  exact (List.rotate_perm w i).sum_eq

/-- Each letter contributes once at each offset when all starting cuts are summed. -/
private theorem sum_window_starts {w : List ℕ} (hp : 0 < w.length) (k : ℕ) :
    (∑ i ∈ Finset.range w.length, windowSum w i k) = k * w.sum := by
  unfold windowSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j ∈ Finset.range k, w.sum := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [windowSum, Nat.add_comm j] using windowSum_full hp j
    _ = _ := by simp

/-- At a maximum of the centered prefix walk every following prefix lies below the mean. -/
private theorem exists_start_le_mean {w : List ℕ} (hp : 0 < w.length) :
    ∃ i < w.length, ∀ k ≤ w.length, windowSum w i k * w.length ≤ k * w.sum := by
  let center (i : ℕ) : ℤ := (w.length : ℤ) * (windowSum w 0 i : ℤ) - (i : ℤ) * w.sum
  have hsplit (i k : ℕ) : windowSum w 0 (i + k) = windowSum w 0 i + windowSum w i k := by
    simp only [windowSum, Nat.zero_add, Finset.sum_range_add]
  have hcenter (i k : ℕ) : center (i + k) =
      center i + (w.length : ℤ) * (windowSum w i k : ℤ) - (k : ℤ) * w.sum := by
    dsimp only [center]
    rw [hsplit]
    push_cast
    ring
  have hperiod (i : ℕ) : center (i + w.length) = center i := by
    rw [hcenter, windowSum_full hp]
    ring
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range w.length) center hne
  have hil := Finset.mem_range.mp hi
  refine ⟨i, hil, ?_⟩
  intro k hk
  have hend : center (i + k) ≤ center i := by
    by_cases hlt : i + k < w.length
    · exact hmax _ (Finset.mem_range.mpr hlt)
    · rw [show i + k = (i + k - w.length) + w.length by omega, hperiod]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  have hbound : (windowSum w i k : ℤ) * (w.length : ℤ) ≤ (k : ℤ) * w.sum := by
    linarith only [hcenter i k, hend]
  exact_mod_cast hbound

/-- A word whose prefixes are the lower mechanical quotients has no edited letters. -/
private theorem edits_eq_zero_of_prefix (v : List ℕ)
    (hprefix : ∀ k ≤ v.length, (v.take k).sum = k * v.sum / v.length) : edits v = 0 := by
  unfold edits
  rw [Finset.card_filter]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hstep := List.sum_take_succ v j hj'
  rw [hprefix (j + 1) (Nat.succ_le_of_lt hj'), hprefix j hj'.le] at hstep
  apply if_neg
  apply not_not_intro
  rw [List.getD_eq_getElem v 0 hj']
  omega

/-- If every rotation has many mechanical edits, some two equal-length factors differ by at least two. -/
theorem unbalanced_of_edits (w : List ℕ) (hp : 0 < w.length)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 * (edits (w.rotate d)) ^ 2) :
    ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum := by
  by_contra hbalanced
  obtain ⟨i, hi, hlow⟩ := exists_start_le_mean hp
  have hprefix (k : ℕ) (hk : k ≤ w.length) : windowSum w i k = k * w.sum / w.length := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [windowSum]
    rcases Nat.eq_or_lt_of_le hk with rfl | hklt
    · rw [windowSum_full hp, Nat.mul_div_cancel_left _ hp]
    have hle : windowSum w i k ≤ k * w.sum / w.length :=
      (Nat.le_div_iff_mul_le hp).mpr (hlow k hk)
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hall (j : ℕ) (hj : j ∈ Finset.range w.length) : windowSum w j k ≤ k * w.sum / w.length := by
      by_contra! hbig
      have hgap : windowSum w i k + 2 ≤ windowSum w j k := by omega
      rw [windowSum_eq_take hp i hk, windowSum_eq_take hp j hk] at hgap
      exact hbalanced ⟨i, j, k, hi, Finset.mem_range.mp hj, hkpos, hklt, hgap⟩
    have hstrict := Finset.sum_lt_sum hall ⟨i, Finset.mem_range.mpr hi, hlt⟩
    rw [sum_window_starts hp, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
    change k * w.sum < w.length * (k * w.sum / w.length) at hstrict
    rw [mul_comm w.length] at hstrict
    exact (not_lt_of_ge (Nat.div_mul_le_self _ _)) hstrict
  have hz : edits (w.rotate i) = 0 := by
    apply edits_eq_zero_of_prefix
    intro k hk
    rw [List.length_rotate] at hk
    rw [List.length_rotate, (List.rotate_perm w i).sum_eq, ← windowSum_eq_take hp i hk]
    exact hprefix k hk
  have h := hedits i
  rw [hz] at h
  omega

/-- At a maximum of the centered walk, every prefix of the rotation is below its mean. -/
theorem centered_prefix {w : List ℕ} (hp : 0 < w.length) :
    ∃ a < w.length, ∀ k ≤ w.length,
      w.length * ((w.rotate a).take k).sum ≤ k * w.sum := by
  obtain ⟨a, ha, h⟩ := exists_start_le_mean hp
  refine ⟨a, ha, fun k hk => ?_⟩
  rw [Nat.mul_comm, ← windowSum_eq_take hp a hk]
  exact h k hk

end SyracuseFactors

/-!
# Cyclic differences of words

The number of disagreements and the sum of positive letter differences are
independent of the starting cut and symmetric under reversal of the lag.
The positive differences control the gain of every shifted prefix within a lap.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The letter at a periodically extended index, with default zero for the empty word. -/
def letter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- Whether the letters at an index and its translate by the lag differ. -/
def differs (w : List ℕ) (t i : ℕ) : Bool := decide (letter w i ≠ letter w (i+t))

/-- The number of disagreements between the word and its translate by the lag. -/
def distance (w : List ℕ) (t : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i => differs w t i)).card

/-- The sum over one lap of the positive differences from shifting by the lag. -/
def mass (w : List ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w.length, (letter w (i+t) - letter w i)

private theorem letter_period (w : List ℕ) (i : ℕ) :
    letter w (i + w.length) = letter w i := by
  simp only [letter, Nat.add_mod_right]

private theorem sum_period (p a : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i + p) = f i) :
    (∑ i ∈ Finset.range p, f (a + i)) = ∑ i ∈ Finset.range p, f i := by
  have ha : (∑ i ∈ Finset.range (a + p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a + i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p + a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, hf]
  rw [Nat.add_comm p a, ha] at hp
  omega

/-- The disagreement count over a lap is independent of its starting cut. -/
theorem distance_translate (w : List ℕ) (t a : ℕ) :
    ((Finset.range w.length).filter (fun i => differs w t (a+i))).card = distance w t := by
  unfold distance
  simp only [Finset.card_filter]
  refine sum_period w.length a (fun i => if differs w t i then 1 else 0) ?_
  intro i
  have h : differs w t (i + w.length) = differs w t i := by
    unfold differs
    rw [Nat.add_right_comm i w.length t, letter_period, letter_period]
  exact congrArg (fun b : Bool => if b then 1 else 0) h

/-- The positive difference sum over a lap is independent of its starting cut. -/
theorem mass_translate (w : List ℕ) (t a : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w (a+i+t) - letter w (a+i))) = mass w t := by
  unfold mass
  refine sum_period w.length a (fun i => letter w (i + t) - letter w i) ?_
  intro i
  simp only [Nat.add_right_comm i w.length t, letter_period]

/-- Complementary lags have the same disagreement count. -/
theorem distance_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    distance w (w.length-t) = distance w t := by
  have hdiff (i : ℕ) : differs w (w.length - t) (t + i) = differs w t i := by
    have hend : t + i + (w.length - t) = i + w.length := by omega
    unfold differs
    rw [hend, letter_period, Nat.add_comm t i]
    by_cases h : letter w i = letter w (i + t)
    · rw [h]
    · simp only [decide_eq_true h, decide_eq_true (Ne.symm h)]
  calc
    _ = ((Finset.range w.length).filter (fun i => differs w (w.length - t) (t + i))).card :=
      (distance_translate w (w.length - t) t).symm
    _ = _ := by simp only [hdiff, distance]

private theorem reverse_mass_eq (w : List ℕ) (t : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t))) = mass w t := by
  have hsum : (∑ i ∈ Finset.range w.length, letter w (i + t)) =
      ∑ i ∈ Finset.range w.length, letter w i := by
    simpa only [Nat.add_comm t] using sum_period w.length t (letter w) (letter_period w)
  have hbalance : (∑ i ∈ Finset.range w.length,
      (letter w (i + t) + (letter w i - letter w (i + t)))) =
      ∑ i ∈ Finset.range w.length, (letter w i + (letter w (i + t) - letter w i)) := by
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum] at hbalance
  exact Nat.add_left_cancel hbalance

/-- Complementary lags have the same positive difference sum. -/
theorem mass_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    mass w (w.length-t) = mass w t := by
  calc
    _ = ∑ i ∈ Finset.range w.length, (letter w (t + i + (w.length - t)) - letter w (t + i)) :=
      (mass_translate w (w.length - t) t).symm
    _ = ∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hend : t + i + (w.length - t) = i + w.length := by omega
      rw [hend, letter_period, Nat.add_comm t i]
    _ = _ := reverse_mass_eq w t

/-- Every disagreement contributes at least one to the sum of absolute differences. -/
theorem twice_mass (w : List ℕ) (t : ℕ) : distance w t ≤ 2 * mass w t := by
  calc
    distance w t ≤ ∑ i ∈ Finset.range w.length,
        ((letter w (i + t) - letter w i) + (letter w i - letter w (i + t))) := by
      unfold distance
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : letter w i = letter w (i + t)
      · simp [differs, h]
      · simp only [differs, decide_eq_true_eq, if_pos h]
        omega
    _ = 2 * mass w t := by
      rw [Finset.sum_add_distrib, reverse_mass_eq, ← mass, two_mul]

private theorem list_sum_eq_index_sum (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private theorem sum_rotate_take {w : List ℕ} (hp : 0 < w.length) (a : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : ((w.rotate a).take k).sum = ∑ i ∈ Finset.range k, letter w (a + i) := by
  have hlen : ((w.rotate a).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < ((w.rotate a).take k).length := by rw [hlen]; exact Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ 0 hi', List.getElem_take]
  simp only [letter, List.getElem_rotate, Nat.add_comm i a,
    List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]

/-- Shifting a prefix of length at most one lap increases its sum by at most the positive mass. -/
theorem shifted_prefix (w : List ℕ) (a t k : ℕ) (hk : k ≤ w.length) :
    ((w.rotate (a+t)).take k).sum ≤ ((w.rotate a).take k).sum + mass w t := by
  by_cases hp : 0 < w.length
  · rw [sum_rotate_take hp (a + t) hk, sum_rotate_take hp a hk]
    calc
      _ ≤ ∑ i ∈ Finset.range k,
          (letter w (a + i) + (letter w (a + i + t) - letter w (a + i))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.add_right_comm a t i]
        omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← mass_translate w t a]
        apply Nat.add_le_add_left
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun _ _ _ => Nat.zero_le _)
  · have hk0 : k = 0 := by omega
    subst k
    simp

end SyracuseLag

/-!
# Binary scale at a low cut of the affine word

The scale is logarithmic in the period. At small periods the two sharper
approximations avoid paying the general logarithm bound.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The number of bits charged for the period and the normalized power gap. -/
def origin_bits (p : ℕ) : ℕ :=
  let q := Nat.log 2 p
  if p < 2^23 then q + 25 else if p < 2^39 then q + 43 else 177 + 76*q

/-- A linear function of the binary logarithm stays below the stated fraction of the period. -/
private lemma wide_bits (q : ℕ) (hq : 39 ≤ q) :
    100 * (177 + 76*q) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    omega

/-- The base charge is small as soon as the period reaches the first candidate. -/
theorem origin_small (p : ℕ) (hp : 190537 ≤ p) : 100 * origin_bits p ≤ p := by
  have hp0 : p ≠ 0 := by omega
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    have hq := Nat.log_lt_of_lt_pow hp0 h
    omega
  · split
    · rename_i h
      have hq := Nat.log_lt_of_lt_pow hp0 h
      omega
    · rename_i h
      have hq := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_gt h)
      exact (wide_bits _ hq).trans (Nat.pow_log_le_self _ hp0)

/-- At all scales the base charge alone exceeds two. -/
theorem origin_three (p : ℕ) : 3 ≤ origin_bits p := by
  unfold origin_bits
  dsimp only
  split_ifs <;> omega

/-- The power ratio and the period together fit into the base charge. -/
theorem power_cap (H p : ℕ) (hp : 0 < p) (hg : 3^p < 2^H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    ∃ T : ℕ, 2 ^ H ≤ T * (2 ^ H - 3 ^ p) ∧ p * T < 2 ^ origin_bits p := by
  obtain ⟨h₁, h₂, h₃⟩ := SyracuseFactors.dyadic_gap H p hp hg hsep
  let q := Nat.log 2 p
  have hq : p < 2 ^ (q+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    refine ⟨2^24, h₁ h, ?_⟩
    have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^24)
    rw [← pow_add] at hh
    exact hh
  · split
    · rename_i h
      refine ⟨2^42, h₂ h, ?_⟩
      have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^42)
      rw [← pow_add] at hh
      exact hh
    · refine ⟨2^101 * p^75, h₃, ?_⟩
      calc
        p * (2^101 * p^75) = 2^101 * p^76 := by
          rw [show (76:ℕ) = 75+1 by rfl, pow_succ p 75]
          rw [← Nat.mul_assoc, Nat.mul_comm p, Nat.mul_assoc, Nat.mul_comm p]
        _ < 2^101 * (2^(q+1))^76 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left hq (by decide : (76:ℕ) ≠ 0)) (by positivity)
        _ = 2^(177+76*q) := by
          rw [← pow_mul, ← pow_add, show 101+(q+1)*76 = 177+76*q by omega]

end SyracuseLag

/-!
# Actual prefixes at one low cut of the word

Choose the origin once, independently of the divisor and of the pairs
chosen in individual columns. A bound on its numerator and the remaining
rows of the lap give the height bound at every prefix.
-/

set_option autoImplicit false

namespace SyracuseColumns

open SyracuseLag
open SyracuseCapacity (excess)

/-- Select the positive sign in the uniform two-logarithm separation bound. -/
private lemma strip_separation {p H : ℕ} (hp : 0 < p) (hg : 3^p < 2^H) :
    1 / ((2:ℝ)^100 * (p:ℝ)^75) < excess H p := by
  have hH : 0 < H := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hg
    exact (not_lt_of_ge (show 1 ≤ (3:ℕ)^p from Nat.succ_le_of_lt (by positivity))) hg
  have hpos : 0 < excess H p := by
    have hpow : (3:ℝ)^p < 2^H := by exact_mod_cast hg
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    exact sub_pos.mpr hlog
  have h := CollatzPade.log_two_log_three_separation H p hH hp
  change 1 / ((2:ℝ)^100 * (p:ℝ)^75) < |excess H p| at h
  rwa [abs_of_pos hpos] at h

/-- Pass from the affine cap at a centered cut to its scaled numerator. -/
private lemma low_numerator {G K X p H T M : ℕ} (hG : 0 < G)
    (hD : G * K = 2^H - 3^p) (hX : 3 * (G * X) ≤ p * 2^H)
    (hT : 2^H ≤ T * (2^H - 3^p)) (hM : p * T < 2^M) :
    3 * X ≤ 2 ^ (Nat.clog 2 K + M) := by
  have hk : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by decide : 1 < 2) K
  apply Nat.le_of_mul_le_mul_left _ hG
  calc
    G * (3 * X) = 3 * (G * X) := by ac_rfl
    _ ≤ p * 2^H := hX
    _ ≤ p * (T * (2^H - 3^p)) := Nat.mul_le_mul_left p hT
    _ = G * (K * (p*T)) := by rw [← hD]; ac_rfl
    _ ≤ G * (2 ^ Nat.clog 2 K * 2^M) := Nat.mul_le_mul_left G (Nat.mul_le_mul hk hM.le)
    _ = _ := by rw [pow_add]

/-- The sum through the next row is obtained by adding its periodic letter. -/
private lemma read_next (w : List ℕ) (a j : ℕ) (hj : j < w.length) :
    ((w.rotate a).take (j+1)).sum = ((w.rotate a).take j).sum + letter w (a+j) := by
  have h := List.sum_take_succ (w.rotate a) j (by simpa using hj)
  have hp : 0 < w.length := by omega
  simpa only [letter, List.getElem_rotate, Nat.add_comm j a,
    List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)] using h

/-- Dropping the nonnegative offsets gives a product inequality for any subinterval. -/
private lemma suffix_rows (w : List ℕ) (a K : ℕ) (X : ℕ → ℕ)
    (hrow : ∀ j, 2^(letter w j) * X (j+1) = 3*X j + K)
    (j n : ℕ) (hn : j+n ≤ w.length) :
    2^((w.rotate a).take j).sum * 3^n * X (a+j) ≤
      2^((w.rotate a).take (j+n)).sum * X (a+(j+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := read_next w a (j+n) (by omega)
    have ht : 3 * X (a+(j+n)) ≤ 2^(letter w (a+(j+n))) * X (a+(j+n)+1) :=
      (Nat.le_add_right _ K).trans_eq (hrow _).symm
    rw [← Nat.add_assoc j n 1, hs, pow_succ 3 n, pow_add 2, ← Nat.add_assoc a (j+n) 1,
      Nat.mul_assoc _ (2^_)]
    calc
      _ = 3 * (2^((w.rotate a).take j).sum * 3^n * X (a+j)) := by ac_rfl
      _ ≤ 3 * (2^((w.rotate a).take (j+n)).sum * X (a+(j+n))) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = 2^((w.rotate a).take (j+n)).sum * (3 * X (a+(j+n))) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ht

/-- Use the upper edge of the power strip to compare both ends of a complete lap. -/
private lemma lap_cap (w : List ℕ) (a K B : ℕ) (X : ℕ → ℕ)
    (hup : 2^w.sum ≤ 2 * 3^w.length) (hsmall : 3 * X a ≤ 2^B)
    (hper : ∀ j, X (j+w.length) = X j)
    (hrow : ∀ j, 2^(letter w j) * X (j+1) = 3*X j + K)
    (j : ℕ) (hj : j ≤ w.length) :
    2^((w.rotate a).take j).sum * X (a+j) ≤ 2^B * 3^j := by
  have hr := suffix_rows w a K X hrow j (w.length-j) (by omega)
  have htake : (w.rotate a).take w.length = w.rotate a :=
    List.take_of_length_le (by simp)
  rw [Nat.add_sub_of_le hj, htake, (List.rotate_perm w a).sum_eq, hper] at hr
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^(w.length-j))
  calc
    _ = 2^((w.rotate a).take j).sum * 3^(w.length-j) * X (a+j) := by ac_rfl
    _ ≤ 2^w.sum * X a := hr
    _ ≤ 2 * 3^w.length * X a := Nat.mul_le_mul_right _ hup
    _ = 2 * X a * 3^w.length := by ac_rfl
    _ ≤ 2^B * 3^w.length := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hj]

/-- There is one centered cut with a simultaneous height bound for all prefixes. -/
theorem prefix_origin (w : List ℕ) (hp : 0 < w.length) (hg : 3^w.length < 2^w.sum)
    (hup : 2^w.sum ≤ 2 * 3^w.length)
    (G K : ℕ) (X : ℕ → ℕ) (hG : 0 < G) (hD : G * K = 2^w.sum - 3^w.length)
    (hX : ∀ i, G * X i = syracuseAffineConstant (w.rotate i))
    (hper : ∀ j, X (j+w.length) = X j)
    (hrow : ∀ j, 2^(letter w j) * X (j+1) = 3*X j + K) :
    ∃ a < w.length,
      (∀ j ≤ w.length, w.length * ((w.rotate a).take j).sum ≤ j * w.sum) ∧
      ∀ j ≤ w.length, 2^((w.rotate a).take j).sum * X (a+j) ≤
        2^(Nat.clog 2 K + origin_bits w.length) * 3^j := by
  obtain ⟨a, ha, hcenter⟩ := SyracuseFactors.centered_prefix hp
  obtain ⟨T, hT, hM⟩ := power_cap w.sum w.length hp hg (strip_separation hp hg)
  refine ⟨a, ha, hcenter, lap_cap w a K _ X hup ?_ hper hrow⟩
  apply low_numerator hG hD _ hT hM
  rw [hX]
  have hsum := (List.rotate_perm w a).sum_eq
  have hrot : 3^(w.rotate a).length < 2^(w.rotate a).sum := by
    rwa [List.length_rotate, hsum]
  have hcap := SyracuseFactors.affine_cap _ 0 hrot (by
    intro k hk
    rw [List.length_rotate] at hk
    rw [List.length_rotate, hsum, Nat.mul_zero, Nat.add_zero]
    exact hcenter k hk.le)
  rwa [List.length_rotate, hsum, Nat.add_zero] at hcap

end SyracuseColumns

/-!
# Integer numerators for an affine orbit

The gcd of the initial affine constant and the power gap divides every
rotated constant. Dividing by that gcd gives odd integer states with a
common additive term equal to the reduced denominator.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The affine constant of two successive words is obtained by composing their rows. -/
private theorem append_affine_constant (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
    rw [ih, pow_add, pow_add]
    ring

/-- Moving the first letter to the end gives the exact row for the affine constants. -/
private theorem rotate_one_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hg : 3 ^ u.length < 2 ^ u.sum) :
    2 ^ u.head! * syracuseAffineConstant (u.rotate 1) =
      3 * syracuseAffineConstant u + (2 ^ u.sum - 3 ^ u.length) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have hbalance :
        2 ^ a * syracuseAffineConstant ((a :: v).rotate 1) + 3 ^ (a :: v).length =
          3 * syracuseAffineConstant (a :: v) + 2 ^ (a :: v).sum := by
      simp only [List.rotate_cons_succ, List.rotate_zero, append_affine_constant,
        List.sum_cons, List.length_cons, syracuseAffineConstant,
        List.length_nil, pow_zero, mul_zero, add_zero]
      rw [pow_add, pow_succ]
      ring
    simp only [List.head!_cons]
    omega

/-- The letter at any cyclic cut is the head of its rotation. -/
private theorem head_cyclic_letter (w : List ℕ) (hp : 0 < w.length) (i : ℕ) :
    (w.rotate i).head! = letter w i := by
  have hi := Nat.mod_lt i hp
  rw [← List.rotate_mod w i, List.head!_eq_head?_getD, List.head?_rotate hi,
    List.getElem?_eq_getElem hi, letter, List.getD_eq_getElem w 0 hi]
  rfl

/-- The first affine term is odd and the later terms are even. -/
private theorem odd_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hpos : ∀ a ∈ u, 0 < a) : Odd (syracuseAffineConstant u) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have ha := hpos a List.mem_cons_self
    change Odd (3 ^ v.length + 2 ^ a * syracuseAffineConstant v)
    exact ((by decide : Odd (3 : ℕ)).pow).add_even
      ((even_two.pow_of_ne_zero ha.ne').mul_right _)

/-- The positive power gap is odd. -/
private theorem odd_affine_gap (w : List ℕ) (hg : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : w.sum ≠ 0 := by
    intro h
    rw [h, pow_zero] at hg
    have hthree : 0 < (3 : ℕ) ^ w.length := by positivity
    omega
  rw [Nat.odd_sub' hg.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero hsum)

/-- An odd cofactor uniquely determines the exponent in a power-of-two factorization. -/
private theorem odd_cofactor_unique {a b x y : ℕ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (he : (2 : ℕ) ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ dvd_zero 2)
  have hy0 : y ≠ 0 := fun hz => hy (hz ▸ dvd_zero 2)
  have hf := congrArg (fun k : ℕ => k.factorization 2) he
  beta_reduce at hf
  rw [Nat.factorization_mul (by positivity) hx0, Nat.factorization_mul (by positivity) hy0,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hx,
    Nat.factorization_eq_zero_of_not_dvd hy] at hf
  have hab : a = b := by simpa only [Nat.add_zero] using hf
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ a by positivity) ?_⟩
  simpa only [hab] using he

/-- The reduced numerators of a primitive affine word are distinct odd periodic
states with a common additive term in the exact rows. -/
theorem scaled_orbit (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hg : 3^w.length < 2^w.sum) :
    let D := 2 ^ w.sum - 3 ^ w.length
    let g := Nat.gcd D (syracuseAffineConstant w)
    let K := D / g
    ∃ X : ℕ → ℕ, 0 < g ∧ 0 < K ∧ g * K = D ∧
      (∀ i, g * X i = syracuseAffineConstant (w.rotate i)) ∧
      (∀ i, X (i+w.length) = X i) ∧
      (∀ i, X i % 2 ≠ 0) ∧
      (∀ i, 2 ^ (letter w i) * X (i+1) = 3 * X i + K) ∧
      (∀ i t, 0 < t → t < w.length → X i ≠ X (i+t)) := by
  intro D g K
  have hw : w ≠ [] := by
    rintro rfl
    simp at hg
  have hp := List.length_pos_iff.mpr hw
  have hD : 0 < D := Nat.sub_pos_of_lt hg
  have hgd : g ∣ D := Nat.gcd_dvd_left _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have hfactorD : g * K = D := Nat.mul_div_cancel' hgd
  have hKpos : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hfactorD
    omega
  have hgodd : Odd g :=
    (Nat.odd_mul.mp (show Odd (g * K) by rw [hfactorD]; exact odd_affine_gap w hg)).1
  have hconst (i : ℕ) :
      2 ^ letter w i * syracuseAffineConstant (w.rotate (i+1)) =
        3 * syracuseAffineConstant (w.rotate i) + D := by
    have hsum := (List.rotate_perm w i).sum_eq
    have hr := rotate_one_affine_constant (w.rotate i) (by simpa using hw)
      (by simpa only [List.length_rotate, hsum] using hg)
    simpa only [head_cyclic_letter w hp i, List.rotate_rotate, List.length_rotate, hsum] using hr
  have hdvd (i : ℕ) : g ∣ syracuseAffineConstant (w.rotate i) := by
    induction i with
    | zero => simpa only [List.rotate_zero] using Nat.gcd_dvd_right D (syracuseAffineConstant w)
    | succ i ih =>
      have h := dvd_add (dvd_mul_of_dvd_right ih 3) hgd
      rw [← hconst i] at h
      exact (hgodd.coprime_two_right.pow_right _).dvd_of_dvd_mul_left h
  let X (i : ℕ) := syracuseAffineConstant (w.rotate i) / g
  have hfactor (i : ℕ) : g * X i = syracuseAffineConstant (w.rotate i) :=
    Nat.mul_div_cancel' (hdvd i)
  have hperiod (i : ℕ) : X (i+w.length) = X i := by
    unfold X
    rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]
  have hodd (i : ℕ) : X i % 2 ≠ 0 := by
    have h := odd_affine_constant (w.rotate i) (by simpa using hw)
      (fun a ha => hpos a (List.mem_rotate.mp ha))
    rw [← hfactor i] at h
    rw [Nat.odd_iff.mp (Nat.odd_mul.mp h).2]
    decide
  have hstep (i : ℕ) : 2 ^ letter w i * X (i+1) = 3 * X i + K := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      _ = 2 ^ letter w i * (g * X (i+1)) := by ring
      _ = 3 * (g * X i) + g * K := by rw [hfactor, hfactor, hfactorD]; exact hconst i
      _ = _ := by ring
  have hnext {i j : ℕ} (he : X i = X j) :
      letter w i = letter w j ∧ X (i+1) = X (j+1) := by
    apply odd_cofactor_unique
      (fun h => hodd (i+1) (Nat.mod_eq_zero_of_dvd h))
      (fun h => hodd (j+1) (Nat.mod_eq_zero_of_dvd h))
    rw [hstep i, hstep j, he]
  refine ⟨X, hgpos, hKpos, hfactorD, hfactor, hperiod, hodd, hstep, ?_⟩
  intro i t ht hlt he
  have hstates (k : ℕ) : X (i+k) = X (i+t+k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih => simpa only [Nat.add_assoc] using (hnext ih).2
  have hrot : w.rotate i = w.rotate (i+t) := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro k _ _
    have h := (hnext (hstates k)).1
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, Nat.add_comm k i, Nat.add_comm k (i+t)] using h
  apply hprim t ht hlt
  apply List.rotate_injective i
  change (w.rotate t).rotate i = w.rotate i
  rw [List.rotate_rotate, Nat.add_comm t i]
  exact hrot.symm

end SyracuseLag

/-!
# Prime valuations of a paired state difference

At every cut the distance between distinct odd states is a positive even
integer. A matched row divides its distance by a power of two and multiplies
it by three, giving exact changes in the two prime valuations.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The dyadic and ternary valuations of the paired distances bound a common
divisor of the distance and follow exact transport when the row offsets agree. -/
theorem valuation_tracks_add (K : ℕ) (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + K ∧ 2^e * y (i+1) = 3*y i + K) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) := by
  let z (i : ℕ) := Nat.dist (x i) (y i)
  let u (i : ℕ) := (z i).factorization 2
  let v (i : ℕ) := (z i).factorization 3
  have hz (i : ℕ) : 0 < z i := Nat.dist_pos_of_ne (hneq i)
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (Nat.prime_two.dvd_iff_one_le_factorization (hz i).ne').mp
    apply Nat.dvd_of_mod_eq_zero
    change Nat.dist (x i) (y i) % 2 = 0
    obtain ⟨hxo, hyo⟩ := hodd i
    rcases le_total (x i) (y i) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  · intro i
    dsimp only [v, z]
    rw [hx, hy]
  · intro i
    have hc : Nat.Coprime (2 ^ u i) (3 ^ v i) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hd : 2 ^ u i * 3 ^ v i ∣ z i :=
      hc.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (z i) 2) (Nat.ordProj_dvd (z i) 3)
    refine (Nat.le_of_dvd (hz i) hd).trans ?_
    change Nat.dist (x i) (y i) ≤ max (x i) (y i)
    rw [Nat.dist_eq_max_sub_min]
    exact Nat.sub_le _ _
  · intro i hi
    obtain ⟨e, he, hxe, hye⟩ := hrow i hi
    have htransport : 2 ^ e * z (i+1) = 3 * z i := by
      dsimp only [z]
      rw [← Nat.dist_mul_left, hxe, hye, Nat.dist_add_add_right, Nat.dist_mul_left]
    have hfac := congrArg Nat.factorization htransport
    have hpow : (2 : ℕ) ^ e ≠ 0 := by positivity
    rw [Nat.factorization_mul hpow (hz (i+1)).ne',
      Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (hz i).ne',
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization] at hfac
    have hu : e + u (i+1) = u i := by
      simpa only [u, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 2) hfac
    have hv : v (i+1) = 1 + v i := by
      simpa only [v, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 3) hfac
    exact ⟨by omega, hv.trans (Nat.add_comm 1 _)⟩

/-- The paired valuation bounds for matched Syracuse rows with unit offset. -/
theorem valuation_tracks (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + 1 ∧ 2^e * y (i+1) = 3*y i + 1) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) :=
  valuation_tracks_add 1 p x y bad hx hy hodd hneq hrow

end SyracuseLag

/-!
# Common columns and spacing of states

Primitivity gives at least one exceptional column. A common stretch of
columns makes the ternary valuation of the difference grow along any
two representatives, including when the stretch crosses the cut.
-/

set_option autoImplicit false

namespace SyracuseColumns

open SyracuseLag

/-- The columns with a representative whose letter differs from the first one. -/
def marks (w : List ℕ) (a g : ℕ) : Finset ℕ :=
  (Finset.range g).filter fun i =>
    ∃ k ∈ Finset.range w.length, i+k*g < w.length ∧
      letter w (a+(i+k*g)) ≠ letter w (a+i)

/-- Taking the residue of the offset from a cut leaves its letter unchanged. -/
private theorem spacing_letter_mod (w : List ℕ) (a x : ℕ) :
    letter w (a + x % w.length) = letter w (a + x) := by
  simp only [letter, Nat.add_mod_mod]

/-- A common column has the same letter at every representative. -/
private theorem common_column_letter (w : List ℕ) (a g x : ℕ) (hg : 0 < g)
    (hp : 0 < w.length) (hd : g ∣ w.length) (h : x % g ∉ marks w a g) :
    letter w (a + x) = letter w (a + x % g) := by
  let y := x % w.length
  let k := y / g
  have hy : y < w.length := Nat.mod_lt _ hp
  have hmod : y % g = x % g := Nat.mod_mod_of_dvd _ hd
  have hdecomp : x % g + k * g = y := by
    rw [← hmod, Nat.mul_comm k g]
    exact Nat.mod_add_div y g
  have hk : k < w.length := (Nat.div_le_self _ _).trans_lt hy
  by_contra hletter
  apply h
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hg),
    k, Finset.mem_range.mpr hk, ?_, ?_⟩
  · rw [hdecomp]
    exact hy
  · rw [hdecomp, spacing_letter_mod]
    exact hletter

/-- A proper positive divisor of a primitive word has an exceptional column. -/
theorem marks_nonempty (w : List ℕ) (a g : ℕ) (hg : 0 < g) (hlt : g < w.length)
    (hd : g ∣ w.length)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) :
    (marks w a g).Nonempty := by
  have hp := hg.trans hlt
  by_contra hempty
  have hclear (j : ℕ) : j % g ∉ marks w a g := fun hj => hempty ⟨_, hj⟩
  have hshift (j : ℕ) : letter w (a + (j + g)) = letter w (a + j) := by
    rw [common_column_letter w a g (j + g) hg hp hd (hclear _),
      common_column_letter w a g j hg hp hd (hclear _), Nat.add_mod_right]
  have hrot : w.rotate (a + g) = w.rotate a := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro j _ _
    have h := hshift j
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, show j + (a + g) = a + (j + g) by omega,
      Nat.add_comm j a] using h
  apply hprim g hg hlt
  apply List.rotate_injective a
  change (w.rotate g).rotate a = w.rotate a
  rw [List.rotate_rotate, Nat.add_comm g a]
  exact hrot

/-- The rows leading to the chosen cut have the same column in every copy. -/
private theorem preceding_column_residue {p g i n : ℕ} (hg : g ≤ p) (hd : g ∣ p)
    (hn : n ≤ g) (k j : ℕ) :
    (i + k * g + (p - n) + j) % g = (i + g - n + j) % g := by
  obtain ⟨q, hq⟩ := Nat.dvd_sub hd (dvd_refl g)
  have hindex : i + k * g + (p - n) + j = (i + g - n + j) + g * (k + q) := by
    rw [Nat.mul_add, Nat.mul_comm g k, ← hq]
    omega
  rw [hindex, Nat.add_mul_mod_self_left]

/-- Two different states after `n` common columns require one state at least `2 * 3^n`. -/
theorem spacing (w : List ℕ) (a g K : ℕ) (X : ℕ → ℕ)
    (hg : 0 < g) (hlt : g < w.length) (hd : g ∣ w.length)
    (hpos : ∀ e ∈ w, 0 < e)
    (hper : ∀ j, X (j+w.length) = X j)
    (hodd : ∀ j, X j % 2 ≠ 0)
    (hrow : ∀ j, 2^(letter w j) * X (j+1) = 3*X j + K)
    (hneq : ∀ j t, 0 < t → t < w.length → X j ≠ X (j+t))
    (i n k l : ℕ) (hi : i < g) (hn : n ≤ g)
    (hk : i+k*g < w.length) (hl : i+l*g < w.length) (hkl : k ≠ l)
    (hclear : ∀ j < n, (i+g-n+j)%g ∉ marks w a g) :
    2 * 3^n ≤ max (X (a+(i+k*g))) (X (a+(i+l*g))) := by
  have hp : 0 < w.length := (Nat.zero_le i).trans_lt (hi.trans hlt)
  let start (m : ℕ) := i + m * g + (w.length - n)
  let x (j : ℕ) := X (a + (start k + j))
  let y (j : ℕ) := X (a + (start l + j))
  let bad (j : ℕ) := decide (letter w (a + (start k + j)) ≠ letter w (a + (start l + j)))
  have hperiod (m j : ℕ) : X (a + (start m + (j + w.length))) = X (a + (start m + j)) := by
    rw [show a + (start m + (j + w.length)) = (a + (start m + j)) + w.length by omega, hper]
  have hxy (j : ℕ) : x j ≠ y j := by
    let base := a + i + (w.length - n) + j
    have hindex (m : ℕ) : a + (start m + j) = base + m * g := by
      dsimp only [start, base]
      omega
    have hordered {d e : ℕ} (hde : d < e) (he : e < w.length) : X (base + d) ≠ X (base + e) := by
      rw [show base + e = (base + d) + (e - d) by omega]
      exact hneq _ _ (by omega) (by omega)
    change X (a + (start k + j)) ≠ X (a + (start l + j))
    rw [hindex k, hindex l]
    rcases lt_or_gt_of_ne hkl with hlt' | hgt'
    · exact hordered (Nat.mul_lt_mul_of_pos_right hlt' hg) (by omega)
    · exact (hordered (Nat.mul_lt_mul_of_pos_right hgt' hg) (by omega)).symm
  have he (j : ℕ) : 0 < letter w j := by
    rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
    exact hpos _ (List.getElem_mem _)
  have hrows (j : ℕ) (hb : bad j = false) : ∃ e : ℕ, 0 < e ∧
      2^e * x (j+1) = 3*x j + K ∧ 2^e * y (j+1) = 3*y j + K := by
    have hsame : letter w (a + (start k + j)) = letter w (a + (start l + j)) := by
      simpa only [bad, decide_eq_false_iff_not, not_not] using hb
    refine ⟨_, he (a + (start k + j)), ?_, ?_⟩
    · simpa only [x, Nat.add_assoc] using hrow (a + (start k + j))
    · rw [hsame]
      simpa only [y, Nat.add_assoc] using hrow (a + (start l + j))
  obtain ⟨u, v, hu, _, hprod, hstep⟩ := valuation_tracks_add K w.length x y bad
    (hperiod k) (hperiod l) (fun j => ⟨hodd _, hodd _⟩) hxy hrows
  have hmatch (j : ℕ) (hj : j < n) : bad j = false := by
    have hboth (m : ℕ) : letter w (a + (start m + j)) = letter w (a + (i+g-n+j)%g) := by
      have hc : (start m + j) % g = (i+g-n+j)%g := preceding_column_residue hlt.le hd hn m j
      rw [← hc]
      exact common_column_letter w a g (start m + j) hg hp hd (by rw [hc]; exact hclear j hj)
    simpa only [bad, decide_eq_false_iff_not, not_not] using (hboth k).trans (hboth l).symm
  have hv (j : ℕ) (hj : j ≤ n) : j ≤ v j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := (hstep j (hmatch j (by omega))).2
      have hprev := ih (by omega)
      omega
  have hfinish (m : ℕ) : X (a + (start m + n)) = X (a + (i + m * g)) := by
    have heq : a + (start m + n) = (a + (i + m * g)) + w.length := by
      dsimp only [start]
      omega
    rw [heq, hper]
  calc
    2 * 3^n ≤ 2^(u n) * 3^(v n) := by
      have htwo : (2 : ℕ)^1 ≤ 2^(u n) := Nat.pow_le_pow_right (by decide) (hu n)
      rw [pow_one] at htwo
      exact Nat.mul_le_mul htwo (Nat.pow_le_pow_right (by decide) (hv n le_rfl))
    _ ≤ max (x n) (y n) := hprod n
    _ = _ := congrArg₂ max (hfinish k) (hfinish l)

end SyracuseColumns

/-!
# Disagreements along translation tracks

The lag visits every representative of a column modulo its gcd with the
period. A nonconstant column has a departure from each of two different
letter values, and distinct columns contribute disjoint sets of departures.
-/

set_option autoImplicit false

namespace SyracuseColumns

open SyracuseLag

/-- A multiple of the gcd is reached in fewer than `p` steps of lag `t` modulo `p`. -/
theorem reach_column {p t g : ℕ} (hp : 0 < p) (hd : Nat.gcd t p = g) (i k : ℕ) :
    ∃ m < p, Nat.ModEq p (i + m*t) (i + k*g) := by
  let u : ℤ := (k : ℤ) * Nat.gcdA t p
  let m : ℕ := (u % (p : ℤ)).toNat
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hm : (m : ℤ) = u % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hlt : (m : ℤ) < p := hm ▸ Int.emod_lt_of_pos u hp'
  have hbez : (g : ℤ) = (t : ℤ) * Nat.gcdA t p + (p : ℤ) * Nat.gcdB t p := by
    rw [← hd]
    exact Nat.gcd_eq_gcd_ab t p
  have hu : u % (p : ℤ) + (p : ℤ) * (u / (p : ℤ)) = u := by
    simpa only [mul_comm] using Int.emod_add_ediv_mul u (p : ℤ)
  have hclock : (k : ℤ)*g = (m : ℤ)*t + (p : ℤ)*(u / (p : ℤ)*t + (k : ℤ)*Nat.gcdB t p) := by
    calc
      _ = u*t + (p : ℤ)*((k : ℤ)*Nat.gcdB t p) := by rw [hbez]; dsimp only [u]; ring
      _ = _ := by
        rw [hm]
        conv_lhs => rw [← hu]
        ring
  refine ⟨m, by exact_mod_cast hlt, Nat.modEq_iff_dvd.mpr
    ⟨u / (p : ℤ)*t + (k : ℤ)*Nat.gcdB t p, ?_⟩⟩
  push_cast
  rw [hclock]
  ring

/-- A path whose endpoint differs from its start has an edge leaving the starting value. -/
private theorem first_letter_exit (f : ℕ → ℕ) (n : ℕ) (h : f 0 ≠ f n) :
    ∃ j < n, f j = f 0 ∧ f j ≠ f (j+1) := by
  induction n with
  | zero => exact (h rfl).elim
  | succ n ih =>
    by_cases hstart : f 0 = f n
    · exact ⟨n, Nat.lt_succ_self n, hstart.symm, fun he => h (hstart.trans he)⟩
    · obtain ⟨j, hj, hvalue, hchange⟩ := ih hstart
      exact ⟨j, hj.trans (Nat.lt_succ_self n), hvalue, hchange⟩

/-- Congruent offsets from a cut have the same letter in the periodic word. -/
private theorem changes_letter_congr (w : List ℕ) (a : ℕ) {x y : ℕ}
    (h : Nat.ModEq w.length x y) : letter w (a+x) = letter w (a+y) := by
  exact congrArg (fun r => w.getD r 0) (h.add_left a)

/-- Each exceptional column contributes at least two disagreements at lag `t`. -/
theorem twice_marks (w : List ℕ) (a g t : ℕ) (hg : 0 < g) (ht : t < w.length)
    (hd : Nat.gcd t w.length = g) :
    2 * (marks w a g).card ≤ distance w t := by
  have hdivp : g ∣ w.length := hd ▸ Nat.gcd_dvd_right t w.length
  have hdivt : g ∣ t := hd ▸ Nat.gcd_dvd_left t w.length
  have hp := hg.trans_le (Nat.le_of_dvd ((Nat.zero_le t).trans_lt ht) hdivp)
  let D := (Finset.range w.length).filter (fun u => differs w t (a+u))
  let F (i : ℕ) := D.filter (fun u => u % g = i)
  have hcards : ∀ i ∈ marks w a g, 2 ≤ (F i).card := by
    intro i hmark
    obtain ⟨hi, k, _, _, hmark'⟩ := Finset.mem_filter.mp hmark
    have hil : i < g := Finset.mem_range.mp hi
    obtain ⟨m, hm, hreach⟩ := reach_column hp hd i k
    let f (j : ℕ) := letter w (a + (i+j*t))
    let r (j : ℕ) := (i+j*t) % w.length
    have hadd (j : ℕ) : Nat.ModEq w.length (i+j*t) (r j) := by
      change (i+j*t) % w.length = (r j) % w.length
      simp only [r, Nat.mod_mod]
    have hvalue (j : ℕ) : f j = letter w (a+r j) := changes_letter_congr w a (hadd j)
    have hstarts : f 0 = letter w (a+i) := by simp only [f, Nat.zero_mul, Nat.add_zero]
    have hends : f 0 ≠ f m := by
      rw [hstarts, show f m = letter w (a+(i+k*g)) from changes_letter_congr w a hreach]
      exact hmark'.symm
    have hloop : f w.length = f 0 := by
      rw [hstarts]
      have hz : Nat.ModEq w.length (w.length*t) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      exact changes_letter_congr w a (by simpa only [Nat.add_zero] using hz.add_left i)
    have hback : f (m+0) ≠ f (m+(w.length-m)) := by
      rw [Nat.add_zero, Nat.add_sub_of_le hm.le, hloop]
      exact hends.symm
    obtain ⟨j, _, hj, hjchange⟩ := first_letter_exit f m hends
    obtain ⟨l, _, hl, hlchange⟩ := first_letter_exit (fun j => f (m+j)) (w.length-m) hback
    have hl' : f (m+l) = f m := by simpa only [Nat.add_zero] using hl
    have hlchange' : f (m+l) ≠ f (m+l+1) := by simpa only [Nat.add_assoc] using hlchange
    have hmem (z : ℕ) (hz : f z ≠ f (z+1)) : r z ∈ F i := by
      have hcolumn : r z % g = i := by
        have hmul : g ∣ z*t := dvd_mul_of_dvd_right hdivt z
        dsimp only [r]
        rw [Nat.mod_mod_of_dvd _ hdivp, Nat.add_mod, Nat.mod_eq_zero_of_dvd hmul,
          Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hil]
      have hnext : f (z+1) = letter w (a+r z+t) := by
        simpa only [f, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
          changes_letter_congr w a ((hadd z).add_right t)
      have hchange : letter w (a+r z) ≠ letter w (a+r z+t) := by
        rw [← hvalue z, ← hnext]
        exact hz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), decide_eq_true hchange⟩,
          hcolumn⟩
    have hdistinct : r j ≠ r (m+l) := by
      intro hr
      apply hends
      rw [← hj, ← hl', hvalue j, hvalue (m+l), hr]
    have hsubset : ({r j, r (m+l)} : Finset ℕ) ⊆ F i := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hmem j hjchange
      · exact hmem (m+l) hlchange'
    simpa [hdistinct] using Finset.card_le_card hsubset
  have hdisjoint : (↑(marks w a g) : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)
  have hsubset : (marks w a g).biUnion F ⊆ D := by
    intro u hu
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp hui).1
  calc
    2 * (marks w a g).card = ∑ _i ∈ marks w a g, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ marks w a g, (F i).card := Finset.sum_le_sum hcards
    _ = ((marks w a g).biUnion F).card := (Finset.card_biUnion hdisjoint).symm
    _ ≤ D.card := Finset.card_le_card hsubset
    _ = distance w t := distance_translate w t a

end SyracuseColumns

/-!
# The dictionary of cyclic windows at one lag

Every window label occurs at a changed source or at the representative of
an untouched residue class. One changed letter supplies consecutive
classes touched by the window comparison.
-/

set_option autoImplicit false

namespace SyracuseWindows

open SyracuseLag SyracuseColumns

/-- An index and its residue are congruent. -/
private theorem dictionary_modEq_residue (p x : ℕ) : Nat.ModEq p x (x % p) := by
  change x % p = (x % p) % p
  rw [Nat.mod_mod]

/-- Congruent cuts have the same cyclic letter. -/
private theorem dictionary_letter_congr (w : List ℕ) {b c : ℕ}
    (h : Nat.ModEq w.length b c) : letter w b = letter w c :=
  congrArg (fun i => w.getD i 0) h

/-- Equality of rotated prefixes of length at most one lap is pointwise equality of letters. -/
private theorem dictionary_factor_eq (w : List ℕ) {L : ℕ} (hL : L ≤ w.length) (b c : ℕ) :
    (w.rotate b).take L = (w.rotate c).take L ↔
      ∀ j < L, letter w (b+j) = letter w (c+j) := by
  have hlen (x : ℕ) : ((w.rotate x).take L).length = L := by
    rw [List.length_take, List.length_rotate, min_eq_left hL]
  have hread (x j : ℕ) (hj : j < L) : ((w.rotate x).take L).getD j 0 = letter w (x+j) := by
    have hj' : j < ((w.rotate x).take L).length := by rwa [hlen]
    have hp : 0 < w.length := (Nat.zero_le j).trans_lt (hj.trans_le hL)
    simp only [List.getD_eq_getElem _ 0 hj', List.getElem_take, List.getElem_rotate,
      letter, Nat.add_comm j x, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]
  constructor
  · intro h j hj
    rw [← hread b j hj, ← hread c j hj, h]
  · intro h
    apply List.ext_getElem (by rw [hlen, hlen])
    intro j hj hj'
    have hjL : j < L := by rwa [hlen] at hj
    have he := (hread b j hjL).trans ((h j hjL).trans (hread c j hjL).symm)
    simpa only [List.getD_eq_getElem _ 0 hj, List.getD_eq_getElem _ 0 hj'] using he

/-- Along a finite translation path the initial label either reaches the end unchanged
or occurs at a changed source. -/
private theorem dictionary_follow {α : Type} (p t : ℕ) (hp : 0 < p) (A : ℕ → α)
    (hper : ∀ {x y : ℕ}, Nat.ModEq p x y → A x = A y) (b n : ℕ) :
    A b = A (b+n*t) ∨ ∃ z < p, A z ≠ A (z+t) ∧ A b = A z := by
  induction n with
  | zero => left; simp only [Nat.zero_mul, Nat.add_zero]
  | succ n ih =>
    rcases ih with he | hchange
    · by_cases hnext : A (b+n*t) = A (b+n*t+t)
      · left
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact he.trans hnext
      · let z := (b+n*t) % p
        have hz := dictionary_modEq_residue p (b+n*t)
        have hsource : A (b+n*t) = A z := hper hz
        have htarget : A (b+n*t+t) = A (z+t) := hper (hz.add_right t)
        refine Or.inr ⟨z, Nat.mod_lt _ hp, ?_, he.trans hsource⟩
        rwa [← hsource, ← htarget]
    · exact Or.inr hchange

/-- The factor dictionary is covered by changed edges and the untouched residue classes. -/
theorem dictionary_bound (w : List ℕ) (t L : ℕ) (ht : 0 < t) (hlt : t < w.length)
    (hL : L ≤ w.length) (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) :
    let p := w.length
    let g := Nat.gcd t p
    let A := fun b : ℕ => (w.rotate b).take L
    let B := (Finset.range p).filter (fun b => A b ≠ A (b+t))
    ((Finset.range p).image A).card ≤ (g-L) + B.card ∧ B.card ≤ L * distance w t := by
  dsimp only
  let p := w.length
  let g := Nat.gcd t p
  let A (b : ℕ) := (w.rotate b).take L
  let B := (Finset.range p).filter (fun b => A b ≠ A (b+t))
  change ((Finset.range p).image A).card ≤ (g-L) + B.card ∧ B.card ≤ L * distance w t
  have hp : 0 < p := ht.trans hlt
  have hg : 0 < g := Nat.gcd_pos_of_pos_left p ht
  have hgp : g ∣ p := Nat.gcd_dvd_right t p
  have hgt : g ∣ t := Nat.gcd_dvd_left t p
  have hgl : g < p := (Nat.le_of_dvd ht hgt).trans_lt hlt
  have hperiod {b c : ℕ} (h : Nat.ModEq p b c) : A b = A c := by
    change b % w.length = c % w.length at h
    dsimp only [A]
    rw [← List.rotate_mod w b, ← List.rotate_mod w c, h]
  have hcomp (b : ℕ) : A b = A (b+t) ↔ ∀ j < L, letter w (b+j) = letter w (b+j+t) := by
    simpa only [A, Nat.add_right_comm b t] using dictionary_factor_eq w hL b (b+t)
  have hmismatch : ∃ b < p, letter w b ≠ letter w (b+t) := by
    by_contra hn
    apply hprim t ht hlt
    have h : (w.rotate 0).take p = (w.rotate t).take p := by
      apply (dictionary_factor_eq w le_rfl 0 t).mpr
      intro j hj
      by_contra hbad
      exact hn ⟨j, hj, by simpa only [Nat.zero_add, Nat.add_comm t j] using hbad⟩
    change (w.rotate 0).take w.length = (w.rotate t).take w.length at h
    rw [List.rotate_zero, List.take_length, ← List.length_rotate w t, List.take_length] at h
    exact h.symm
  let back (x j : ℕ) := (x+(p-j)) % p
  have hback (x j : ℕ) (hj : j ≤ p) : Nat.ModEq p (back x j + j) x := by
    have h := (dictionary_modEq_residue p (x+(p-j))).symm.add_right j
    rw [show x+(p-j)+j = x+p by omega] at h
    exact h.trans (by change (x+p) % p = x % p; rw [Nat.add_mod_right])
  have hadvance {b c : ℕ} (hb : b < p) (h : Nat.ModEq g b c) :
      A b = A c ∨ ∃ z ∈ B, A b = A z := by
    have hcg : Nat.ModEq g c (c+p) := by
      have hz := (Nat.modEq_zero_iff_dvd.mpr hgp).symm.add_left c
      simpa only [Nat.add_zero] using hz
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : b ≤ c+p)).mp (h.trans hcg)
    obtain ⟨m, _, hm⟩ := reach_column hp rfl b k
    have he : b+k*g = c+p := by rw [Nat.mul_comm k g, ← hk, Nat.add_sub_of_le (by omega)]
    rw [he] at hm
    have hc : A (b+m*t) = A c := hperiod (hm.trans (by
      change (c+p) % p = c % p
      rw [Nat.add_mod_right]))
    rcases dictionary_follow p t hp A @hperiod b m with heq | ⟨z, hz, hbad, heq⟩
    · exact Or.inl (heq.trans hc)
    · exact Or.inr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, hbad⟩, heq⟩
  let touched := B.image (fun b => b % g)
  let clear := (Finset.range g) \ touched
  have hsub : touched ⊆ Finset.range g := by
    intro z hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (Nat.mod_lt _ hg)
  have hcover : ((Finset.range p).image A) ⊆ (B ∪ clear).image A := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    let r := b % g
    have hr : ∃ c ∈ B ∪ clear, Nat.ModEq g b c := by
      by_cases h : r ∈ touched
      · obtain ⟨c, hc, he⟩ := Finset.mem_image.mp h
        exact ⟨c, Finset.mem_union_left _ hc, he.symm⟩
      · have hc : r ∈ clear := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hg), h⟩
        exact ⟨r, Finset.mem_union_right _ hc, dictionary_modEq_residue g b⟩
    obtain ⟨c, hc, hm⟩ := hr
    rcases hadvance (Finset.mem_range.mp hb) hm with he | ⟨z, hz, he⟩
    · exact Finset.mem_image.mpr ⟨c, hc, he.symm⟩
    · exact Finset.mem_image.mpr ⟨z, Finset.mem_union_left _ hz, he.symm⟩
  have htouched : min g L ≤ touched.card := by
    obtain ⟨b, _, hb⟩ := hmismatch
    rw [← Finset.card_range (min g L)]
    apply Finset.card_le_card_of_injOn (fun j => back b j % g)
    · intro j hj
      have hj' : j < min g L := Finset.mem_range.mp hj
      have hjL : j < L := hj'.trans_le (min_le_right _ _)
      have hm := hback b j (hjL.le.trans hL)
      have hB : back b j ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
        intro he
        exact hb ((dictionary_letter_congr w hm).symm.trans
          (((hcomp _).mp he j hjL).trans (dictionary_letter_congr w (hm.add_right t))))
      change back b j % g ∈ B.image (fun x : ℕ => x % g)
      exact Finset.mem_image.mpr ⟨back b j, hB, rfl⟩
    · intro j hj k hk h
      have hjg := (Finset.mem_range.mp hj).trans_le (min_le_left _ _)
      have hkg := (Finset.mem_range.mp hk).trans_le (min_le_left _ _)
      have hm : Nat.ModEq g (b+(p-j)) (b+(p-k)) := by
        change (b+(p-j)) % g = (b+(p-k)) % g
        simpa only [back, Nat.mod_mod_of_dvd _ hgp] using h
      have he := hm.add_right (j+k)
      rw [show b+(p-j)+(j+k) = k+(b+p) by omega,
        show b+(p-k)+(j+k) = j+(b+p) by omega] at he
      have he' := Nat.ModEq.add_right_cancel' (b+p) he
      change k % g = j % g at he'
      rw [Nat.mod_eq_of_lt hkg, Nat.mod_eq_of_lt hjg] at he'
      exact he'.symm
  have hclear : clear.card ≤ g-L := by
    have hc : clear.card = g - touched.card := by
      dsimp only [clear]
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    omega
  let D := (Finset.range p).filter (fun b => differs w t b)
  have htranslate : B ⊆ ((Finset.range L).product D).image (fun ij => back ij.2 ij.1) := by
    intro b hb
    obtain ⟨hb, hneq⟩ := Finset.mem_filter.mp hb
    have hbp : b < p := Finset.mem_range.mp hb
    have hfail : ∃ j < L, letter w (b+j) ≠ letter w (b+j+t) := by
      by_contra hnone
      apply hneq
      apply (hcomp b).mpr
      intro j hj
      by_contra hbad
      exact hnone ⟨j, hj, hbad⟩
    obtain ⟨j, hj, hbad⟩ := hfail
    let x := (b+j) % p
    have hx : Nat.ModEq p (b+j) x := dictionary_modEq_residue _ _
    have hgcd := Nat.ModEq.add_right_cancel' j ((hback x j (hj.le.trans hL)).trans hx.symm)
    have he : back x j = b := by
      change (back x j) % p = b % p at hgcd
      rwa [Nat.mod_eq_of_lt (show back x j < p from Nat.mod_lt _ hp), Nat.mod_eq_of_lt hbp] at hgcd
    refine Finset.mem_image.mpr ⟨(j,x), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, ?_⟩, he⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), decide_eq_true ?_⟩
    exact fun hn => hbad ((dictionary_letter_congr w hx).trans
      (hn.trans (dictionary_letter_congr w (hx.add_right t)).symm))
  constructor
  · calc
      _ ≤ ((B ∪ clear).image A).card := Finset.card_le_card hcover
      _ ≤ (B ∪ clear).card := Finset.card_image_le
      _ ≤ B.card + clear.card := Finset.card_union_le B clear
      _ ≤ _ := by omega
  · calc
      _ ≤ (((Finset.range L).product D).image (fun ij => back ij.2 ij.1)).card :=
        Finset.card_le_card htranslate
      _ ≤ ((Finset.range L).product D).card := Finset.card_image_le
      _ = _ := by
        change ((Finset.range L) ×ˢ D).card = L * D.card
        simp only [Finset.card_product, Finset.card_range]

end SyracuseWindows

/-!
# Counting low windows by their labels

In each counted fiber a start of maximal height supplies a single
offset. At that offset, the spaced heights inject into the rank range.
-/

set_option autoImplicit false

namespace SyracuseWindows

open scoped BigOperators Classical

/-- The counted starts occupy at most q ranks for each factor label. -/
theorem rank_bound (p L F q : ℕ) (A : ℕ → List ℕ) (X : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (hfloor : ∀ i, F ≤ X i)
    (hdistinct : ∀ b < p, ∀ c < p, b ≠ c → X b ≠ X c)
    (hpos : ∀ b, ∀ j ≤ L, 0 < Z b j)
    (hsame : ∀ b c, A b = A c → ∀ j ≤ L, Z b j = Z c j)
    (hspace : ∀ b c, A b = A c → X b < X c → ∀ j ≤ L, X (b+j) + Z b j ≤ X (c+j)) :
    ((Finset.range p).filter (fun b =>
      ∃ j ∈ Finset.range (L+1), X (b+j) < F + q * Z b j)).card ≤
        q * ((Finset.range p).image A).card := by
  let T := (Finset.range p).filter (fun b =>
    ∃ j ∈ Finset.range (L+1), X (b+j) < F + q * Z b j)
  let D := (Finset.range p).image A
  have hcount {b : ℕ} (hb : b ∈ T) :
      b < p ∧ ∃ j ∈ Finset.range (L+1), X (b+j) < F + q * Z b j := by
    simpa only [T, Finset.mem_filter, Finset.mem_range] using hb
  have hsize (label : List ℕ) : (T.filter (fun b => A b = label)).card ≤ q := by
    let U := T.filter (fun b => A b = label)
    have hfiber {b : ℕ} (hb : b ∈ U) : b ∈ T ∧ A b = label := by
      simpa only [U, Finset.mem_filter] using hb
    change U.card ≤ q
    by_cases hU : U.Nonempty
    · obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image U X hU
      obtain ⟨j, hj, hlow⟩ := (hcount (hfiber hc).1).2
      have hjL : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      let z := Z c j
      have hz : 0 < z := hpos c j hjL
      let f (b : ℕ) := (X (b+j)-F)/z
      have hstart {b : ℕ} (hb : b ∈ U) : b < p := (hcount (hfiber hb).1).1
      have hlabel {b : ℕ} (hb : b ∈ U) : A b = A c := (hfiber hb).2.trans (hfiber hc).2.symm
      have hvertex {b : ℕ} (hb : b ∈ U) : X (b+j) ≤ X (c+j) := by
        by_cases hbc : b = c
        · subst b
          exact le_rfl
        · have hlt := lt_of_le_of_ne (hmax b hb) (hdistinct b (hstart hb) c (hstart hc) hbc)
          have hgap := hspace b c (hlabel hb) hlt j hjL
          omega
      have hrank {b d : ℕ} (hb : b ∈ U) (hd : d ∈ U) (hbd : X b < X d) :
          f b < f d := by
        have hgap := hspace b d ((hlabel hb).trans (hlabel hd).symm) hbd j hjL
        have heq : Z b j = z := hsame b c (hlabel hb) j hjL
        rw [heq] at hgap
        have hsub : (X (b+j)-F)+z ≤ X (d+j)-F := by
          have hbF := hfloor (b+j)
          omega
        apply Nat.lt_of_succ_le
        change (X (b+j)-F)/z+1 ≤ (X (d+j)-F)/z
        apply (Nat.le_div_iff_mul_le hz).mpr
        rw [Nat.add_mul, Nat.one_mul]
        exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) z).trans hsub
      rw [← Finset.card_range q]
      apply Finset.card_le_card_of_injOn f
      · intro b hb
        apply Finset.mem_range.mpr
        change (X (b+j)-F)/z < q
        apply (Nat.div_lt_iff_lt_mul hz).mpr
        have hle := hvertex hb
        have hbF := hfloor (b+j)
        change X (c+j) < F+q*z at hlow
        omega
      · intro b hb d hd heq
        by_contra hne
        rcases lt_or_gt_of_ne (hdistinct b (hstart hb) d (hstart hd) hne) with hlt | hgt
        · exact (ne_of_lt (hrank hb hd hlt)) heq
        · exact (ne_of_lt (hrank hd hb hgt)) heq.symm
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.card_empty, Nat.zero_le]
  have hmap : Set.MapsTo A (T : Set ℕ) (D : Set (List ℕ)) := by
    intro b hb
    exact Finset.mem_image_of_mem A (Finset.mem_range.mpr (hcount hb).1)
  change T.card ≤ q * D.card
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _ ∈ D, q := Finset.sum_le_sum (fun label _ => hsize label)
    _ = _ := by simp [Nat.mul_comm]

end SyracuseWindows

/-!
# Spacing at every vertex of an equal factor

The parity of the terminal difference determines a common dyadic divisor
of the starting difference. Transporting this divisor through the rows
gives a spacing bound at every vertex of the two paths.
-/

set_option autoImplicit false

namespace SyracuseWindows

open SyracuseLag
open scoped BigOperators

/-- The clock accumulated in the first `j` rows from cut `b`. -/
def clock_sum (w : List ℕ) (b j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, letter w (b+i)

/-- The spacing from the remaining dyadic clock and the elapsed ternary clock. -/
def step_space (w : List ℕ) (L b j : ℕ) : ℕ :=
  2^(clock_sum w b L - clock_sum w b j + 1) * 3^j

/-- The factor reads the successive periodic letters from its starting cut. -/
private theorem window_indexed (w : List ℕ) (b L : ℕ) (hL : L ≤ w.length) :
    (w.rotate b).take L = List.ofFn (fun i : Fin L => letter w (b+i)) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_rotate, min_eq_left hL, List.length_ofFn]
  · intro i _ hi
    have hi' : i < L := by simpa only [List.length_ofFn] using hi
    have hw := (Nat.zero_le i).trans_lt (hi'.trans_le hL)
    simp only [List.getElem_take, List.getElem_rotate, List.getElem_ofFn,
      Nat.add_comm i b, letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hw)]

/-- Equal factors have equal periodic letters at all offsets in the factor. -/
private theorem window_letters_eq (w : List ℕ) (L b c : ℕ) (hL : L ≤ w.length)
    (heq : (w.rotate b).take L = (w.rotate c).take L) :
    ∀ i < L, letter w (b+i) = letter w (c+i) := by
  rw [window_indexed w b L hL, window_indexed w c L hL] at heq
  intro i hi
  exact congrFun (List.ofFn_injective heq) (⟨i, hi⟩ : Fin L)

/-- Equality of the rows of a prefix gives equality of its two clocks. -/
private theorem window_clocks_eq {w : List ℕ} {b c j : ℕ}
    (h : ∀ i < j, letter w (b+i) = letter w (c+i)) :
    clock_sum w b j = clock_sum w c j :=
  Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

/-- Splitting a path adds the clocks of the two consecutive pieces. -/
private theorem split_window_clock (w : List ℕ) (b j n : ℕ) :
    clock_sum w b (j+n) = clock_sum w b j + clock_sum w (b+j) n := by
  unfold clock_sum
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- The spacing at the same vertex is equal on two occurrences of a factor. -/
theorem equal_spacing (w : List ℕ) (L b c : ℕ) (hL : L ≤ w.length)
    (heq : (w.rotate b).take L = (w.rotate c).take L) :
    ∀ j ≤ L, step_space w L b j = step_space w L c j := by
  intro j hj
  have h := window_letters_eq w L b c hL heq
  have hfull := window_clocks_eq h
  have hprefix := window_clocks_eq (fun i hi => h i (hi.trans_le hj))
  simp only [step_space, hfull, hprefix]

/-- Two ordered occurrences of a factor are separated at every vertex by its spacing. -/
theorem path_spacing (w : List ℕ) (L b c K : ℕ) (X : ℕ → ℕ)
    (hL : L ≤ w.length) (hodd : ∀ i, X i % 2 ≠ 0)
    (hrow : ∀ i, 2^(letter w i) * X (i+1) = 3*X i + K)
    (heq : (w.rotate b).take L = (w.rotate c).take L) (hlt : X b < X c) :
    ∀ j ≤ L, X (b+j) + step_space w L b j ≤ X (c+j) := by
  let z (j : ℕ) := X (c+j) - X (b+j)
  have hletters := window_letters_eq w L b c hL heq
  have hstep (i : ℕ) (hi : i < L) : 2 ^ letter w (b+i) * z (i+1) = 3 * z i := by
    have hb : 2 ^ letter w (b+i) * X (b+(i+1)) = 3 * X (b+i) + K := by
      simpa only [Nat.add_assoc] using hrow (b+i)
    have hc : 2 ^ letter w (b+i) * X (c+(i+1)) = 3 * X (c+i) + K := by
      rw [hletters i hi]
      simpa only [Nat.add_assoc] using hrow (c+i)
    dsimp only [z]
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, hc, hb, Nat.add_sub_add_right]
  have htransport (i : ℕ) (hi : i ≤ L) :
      2 ^ clock_sum w b i * z i = 3 ^ i * z 0 := by
    induction i with
    | zero => simp [clock_sum]
    | succ i ih =>
      have hi' : i < L := Nat.lt_of_succ_le hi
      have hclock : clock_sum w b (i+1) = clock_sum w b i + letter w (b+i) := by
        unfold clock_sum
        rw [Finset.sum_range_succ]
      calc
        _ = 2 ^ clock_sum w b i * (2 ^ letter w (b+i) * z (i+1)) := by
          rw [hclock, pow_add, mul_assoc]
        _ = 3 * (2 ^ clock_sum w b i * z i) := by
          rw [hstep i hi']
          ac_rfl
        _ = _ := by rw [ih hi'.le, pow_succ' 3 i, mul_assoc]
  have heven : 2 ∣ z L := by
    have hb := hodd (b+L)
    have hc := hodd (c+L)
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [z]
    omega
  have hmul : 2 ^ (clock_sum w b L + 1) ∣ 3^L * z 0 := by
    rw [← htransport L le_rfl, pow_succ]
    exact mul_dvd_mul_left _ heven
  have hcop : Nat.Coprime (2 ^ (clock_sum w b L + 1)) (3^L) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨n, hzero⟩ := hcop.dvd_of_dvd_mul_left hmul
  have hz0 : 0 < z 0 := by simpa only [z, Nat.add_zero] using Nat.sub_pos_of_lt hlt
  have hn : 1 ≤ n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    rw [hn0, mul_zero] at hzero
    omega
  intro j hj
  have hsplit : clock_sum w b L = clock_sum w b j + clock_sum w (b+j) (L-j) := by
    calc
      _ = clock_sum w b (j+(L-j)) := by rw [Nat.add_sub_of_le hj]
      _ = _ := split_window_clock w b j (L-j)
  have hclock : clock_sum w b j ≤ clock_sum w b L := by omega
  have hexponent : clock_sum w b j + (clock_sum w b L - clock_sum w b j + 1) =
      clock_sum w b L + 1 := by omega
  have hz : z j = step_space w L b j * n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ)^clock_sum w b j by positivity)
    calc
      _ = 3^j * z 0 := htransport j hj
      _ = 3^j * (2 ^ (clock_sum w b L + 1) * n) := by rw [hzero]
      _ = 2 ^ (clock_sum w b j + (clock_sum w b L - clock_sum w b j + 1)) *
          (3^j * n) := by rw [hexponent]; ac_rfl
      _ = _ := by rw [step_space, pow_add]; ac_rfl
  have hbound := Nat.mul_le_mul_left (step_space w L b j) hn
  rw [mul_one, ← hz] at hbound
  have hpositive : 0 < step_space w L b j := by unfold step_space; positivity
  dsimp only [z] at hbound
  omega

/-- Every vertex spacing is at least two to the power of one plus the length. -/
theorem minimum_spacing (w : List ℕ) (L b j : ℕ) (hpos : ∀ e ∈ w, 0 < e)
    (hL : L ≤ w.length) (hj : j ≤ L) :
    2^(L+1) ≤ step_space w L b j := by
  have htail : L-j ≤ clock_sum w (b+j) (L-j) := by
    unfold clock_sum
    calc
      L-j = ∑ _i ∈ Finset.range (L-j), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hw : 0 < w.length := by omega
        have hm := Nat.mod_lt (b+j+i) hw
        rw [letter, List.getD_eq_getElem w 0 hm]
        exact Nat.succ_le_of_lt (hpos _ (List.getElem_mem hm))
  have hsplit : clock_sum w b L = clock_sum w b j + clock_sum w (b+j) (L-j) := by
    calc
      _ = clock_sum w b (j+(L-j)) := by rw [Nat.add_sub_of_le hj]
      _ = _ := split_window_clock w b j (L-j)
  have hpower : L+1 ≤ (clock_sum w b L - clock_sum w b j + 1) + j := by omega
  calc
    _ ≤ 2 ^ ((clock_sum w b L - clock_sum w b j + 1) + j) :=
      Nat.pow_le_pow_right (by decide) hpower
    _ = 2 ^ (clock_sum w b L - clock_sum w b j + 1) * 2^j := pow_add _ _ _
    _ ≤ step_space w L b j := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) j)

end SyracuseWindows

/-!
# Low neighborhoods and the two endpoint tests

The spacing at a single witness vertex gives a simultaneous bound for
the whole set of starts. The terminal threshold is independent of the
letters and a translation restores the original indexing of the cuts.
-/

set_option autoImplicit false

namespace SyracuseWindows

open SyracuseLag
open scoped Classical

/-- A periodic sequence gives the same count at any translate of one lap. -/
theorem count_shift (p a : ℕ) (X : ℕ → ℕ) (hper : ∀ i, X (i+p) = X i)
    (V : ℕ → Prop) [DecidablePred V] :
    ((Finset.range p).filter (fun b => V (X (b+a)))).card =
      ((Finset.range p).filter (fun b => V (X b))).card := by
  let f (i : ℕ) := if V (X i) then 1 else 0
  have he : (∑ i ∈ Finset.range (a+p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a+i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p+a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, f, hper]
  rw [Nat.add_comm p a, he, Nat.add_comm (∑ i ∈ Finset.range p, f i)] at hp
  have hf := Nat.add_left_cancel hp
  simpa only [Finset.card_filter, Nat.add_comm a, f] using hf

/-- A proper-lag distinctness condition separates any two cuts of one lap. -/
private theorem separate (p : ℕ) (X : ℕ → ℕ)
    (hneq : ∀ i t, 0 < t → t < p → X i ≠ X (i+t)) :
    ∀ b < p, ∀ c < p, b ≠ c → X b ≠ X c := by
  have hpair (b c : ℕ) (hbc : b < c) (hc : c < p) : X b ≠ X c := by
    have h := hneq b (c-b) (by omega) (by omega)
    rwa [Nat.add_sub_of_le hbc.le] at h
  intro b hb c hc hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hpair b c h hc
  · exact (hpair c b h hb).symm

/-- The rank, neighborhood and terminal counts have the same dictionary cost. -/
theorem low_bounds (w : List ℕ) (L F q K : ℕ) (X : ℕ → ℕ)
    (hpos : ∀ e ∈ w, 0 < e) (hL : L ≤ w.length) (hfloor : ∀ i, F ≤ X i)
    (hper : ∀ i, X (i+w.length) = X i) (hodd : ∀ i, X i % 2 ≠ 0)
    (hrow : ∀ i, 2^(letter w i) * X (i+1) = 3*X i + K)
    (hneq : ∀ i t, 0 < t → t < w.length → X i ≠ X (i+t)) :
    let I := Finset.range w.length
    let P := (I.image (fun b => (w.rotate b).take L)).card
    (I.filter (fun b => ∃ j ∈ Finset.range (L+1),
      X (b+j) < F + q * step_space w L b j)).card ≤ q * P ∧
    (I.filter (fun b => ∃ j ∈ Finset.range (L+1),
      X (b+j) < F + q * 2^(L+1))).card ≤ q * P ∧
    (I.filter (fun b => X b < F + q * (2 * 3^L))).card ≤ q * P := by
  intro I P
  have hr := rank_bound w.length L F q (fun b => (w.rotate b).take L) X
    (step_space w L) hfloor (separate w.length X hneq)
    (by intros; unfold step_space; positivity)
    (fun b c => equal_spacing w L b c hL)
    (fun b c => path_spacing w L b c K X hL hodd hrow)
  refine ⟨hr, le_trans (Finset.card_le_card ?_) hr, ?_⟩
  · intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    obtain ⟨hi, j, hj, ht⟩ := hb
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact ⟨hi, j, hj, ht.trans_le (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (minimum_spacing w L b j hpos hL hj')) _)⟩
  · rw [← count_shift w.length L X hper (fun x => x < F + q * (2 * 3^L))]
    apply le_trans (Finset.card_le_card ?_) hr
    intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    obtain ⟨hi, ht⟩ := hb
    refine ⟨hi, L, Finset.mem_range.mpr (by omega), ?_⟩
    simpa only [step_space, Nat.sub_self, Nat.zero_add, pow_one] using ht

end SyracuseWindows

/-!
# Counting from the prefix clocks

The exponent comparison at any vertex implies the corresponding strict
height bound. Reducing the offset from the chosen origin modulo the period
allows the same comparison across that origin.
-/

set_option autoImplicit false

namespace SyracuseWindows

open SyracuseLag
open scoped Classical

/-- A vertex has the same height at the canonical offset from a fixed origin. -/
private theorem residue_height (X : ℕ → ℕ) (p a : ℕ) (ha : a < p)
    (hper : ∀ i, X (i+p) = X i) (n : ℕ) : X (a+((n+p-a)%p)) = X n := by
  have hmod (k : ℕ) : X (a+k%p) = X (a+k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < p
      · rw [Nat.mod_eq_of_lt hk]
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ k), ih (k-p) (by omega)]
      exact (hper (a+(k-p))).symm.trans (congrArg X (by omega))
  rw [hmod, Nat.add_sub_of_le (by omega : a ≤ n+p), hper]

/-- A letter test at any vertex and a simpler test at all terminal vertices. -/
theorem projected (w : List ℕ) (a B L F q K : ℕ) (S X : ℕ → ℕ)
    (ha : a < w.length) (hpos : ∀ e ∈ w, 0 < e) (hL : L ≤ w.length)
    (hfloor : ∀ i, F ≤ X i) (hper : ∀ i, X (i+w.length) = X i)
    (hodd : ∀ i, X i % 2 ≠ 0)
    (hrow : ∀ i, 2^(letter w i) * X (i+1) = 3*X i + K)
    (hneq : ∀ i t, 0 < t → t < w.length → X i ≠ X (i+t))
    (hcap : ∀ r ≤ w.length, 2^S r * X (a+r) ≤ 2^B * 3^r) :
    let p := w.length
    let I := Finset.range p
    let P := (I.image (fun b => (w.rotate b).take L)).card
    (I.filter (fun b => ∃ j ∈ Finset.range (L+1),
      let r := (b+j+p-a)%p
      2^B * 3^r < 2^S r * (F + q * step_space w L b j))).card ≤ q * P ∧
    (I.filter (fun r => 2^B * 3^r < 2^(S r+1) * 3^L)).card ≤ P := by
  intro p I P
  have hr := (low_bounds w L F q K X hpos hL hfloor hper hodd hrow hneq).1
  have ht := (low_bounds w L 0 1 K X hpos hL (fun _ => Nat.zero_le _) hper hodd hrow hneq).2.2
  simp only [Nat.one_mul, Nat.zero_add] at ht
  refine ⟨le_trans (Finset.card_le_card ?_) hr, ?_⟩
  · intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    obtain ⟨hi, j, hj, hv⟩ := hb
    refine ⟨hi, j, hj, ?_⟩
    let r := (b+j+p-a)%p
    have h := (hcap r (Nat.mod_lt _ (by omega : 0 < p)).le).trans_lt hv
    have he : X (a+r) = X (b+j) := residue_height X p a ha hper (b+j)
    rw [he] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · rw [← count_shift w.length a X hper (fun x => x < 2 * 3^L)] at ht
    apply le_trans (Finset.card_le_card ?_) ht
    intro r hr'
    obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hr'
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    rw [pow_succ, Nat.mul_assoc] at hb
    rw [Nat.add_comm r a]
    exact Nat.lt_of_mul_lt_mul_left ((hcap r (Finset.mem_range.mp hi).le).trans_lt hb)

end SyracuseWindows

/-!
# Simultaneous bounds for all sliding windows

At most a prescribed number of ranks per factor can have a low vertex.
In the upper power strip a single clock origin also gives letter tests
for the same bounds at all ranks and lengths.
-/

set_option autoImplicit false

namespace SyracuseWindows

/-- Write the count of changed letters with explicit periodic indexing. -/
private theorem explicit_count (w : List ℕ) (t : ℕ) : SyracuseLag.distance w t =
    ((Finset.range w.length).filter fun i =>
      w.getD (i%w.length) 0 ≠ w.getD ((i+t)%w.length) 0).card := by
  apply congrArg Finset.card
  ext i
  simp [SyracuseLag.differs, SyracuseLag.letter]

end SyracuseWindows

open SyracuseWindows

/-- Count low windows through their factor labels and the spacing of equal paths.
The rank bound allows a different choice of vertex at every counted start. -/
theorem syracuse_primitive_word_low_windows (w : List ℕ)
    (hpositive : ∀ e ∈ w, 0 < e)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3^w.length < 2^w.sum) :
    let p := w.length
    let H := w.sum
    let D := 2^H - 3^p
    let G := Nat.gcd D (syracuseAffineConstant w)
    let K := D / G
    let X := fun i : ℕ => syracuseAffineConstant (w.rotate i) / G
    let I := Finset.range p
    let count := fun V : ℕ → Prop => (@Finset.filter ℕ V (fun i => Classical.propDecidable (V i)) I).card
    let A := fun L b : ℕ => (w.rotate b).take L
    let P := fun L : ℕ => (I.image (A L)).card
    let E := fun b j : ℕ => ∑ i ∈ Finset.range j, w.getD ((b+i)%p) 0
    let Z := fun L b j : ℕ => 2^(E b L - E b j + 1) * 3^j
    (∀ L ≤ p, ∀ t : ℕ, 0 < t → t < p →
      let g := Nat.gcd t p
      let d := (I.filter fun i => w.getD (i%p) 0 ≠ w.getD ((i+t)%p) 0).card
      let m := (I.filter fun b => A L b ≠ A L (b+t)).card
      P L ≤ (g-L) + m ∧ m ≤ L*d) ∧
    (∀ L ≤ p, ∀ F q : ℕ, (∀ i, F ≤ X i) →
      count (fun b => ∃ j ∈ Finset.range (L+1),
        X (b+j) < F + q * Z L b j) ≤ q * P L ∧
      count (fun b => ∃ j ∈ Finset.range (L+1),
        X (b+j) < F + q * 2^(L+1)) ≤ q * P L ∧
      (I.filter (fun b => X b < F + q * (2 * 3^L))).card ≤ q * P L) ∧
    (2^H ≤ 2 * 3^p →
      let l := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then l+25 else if p < 2^39 then l+43 else 177+76*l)
      ∃ a < p,
        let S := fun r : ℕ => ((w.rotate a).take r).sum
        (∀ r ≤ p, p*S r ≤ r*H) ∧
        ∀ L ≤ p,
          (∀ F q : ℕ, (∀ i, F ≤ X i) →
            count (fun b => ∃ j ∈ Finset.range (L+1),
              let r := (b+j+p-a)%p
              2^B * 3^r < 2^S r * (F + q * Z L b j)) ≤ q * P L) ∧
          (I.filter (fun r => 2^B * 3^r < 2^(S r+1) * 3^L)).card ≤ P L) := by
  intro p H D G K X I count A P E Z
  have hp : 0 < p := by
    apply List.length_pos_iff.mpr
    rintro rfl
    simp at hgap
  obtain ⟨Y, hG, _, hD, hY, hper, hodd, hrow, hneq⟩ :=
    SyracuseLag.scaled_orbit w hpositive hprimitive hgap
  have hXY : X = Y := by
    funext i
    change syracuseAffineConstant (w.rotate i) / G = Y i
    rw [← hY, Nat.mul_div_cancel_left _ hG]
  refine ⟨?_, ?_, ?_⟩
  · intro L hL t ht hlt g d m
    obtain ⟨hc, hd⟩ := dictionary_bound w t L ht hlt hL hprimitive
    rw [explicit_count] at hd
    exact ⟨hc, hd⟩
  · intro L hL F q hf
    rw [hXY] at hf ⊢
    exact low_bounds w L F q K Y hpositive hL hf hper hodd hrow hneq
  · intro hup l B
    obtain ⟨a, ha, hc, hcap⟩ :=
      SyracuseColumns.prefix_origin w hp hgap hup G K Y hG hD hY hper hrow
    refine ⟨a, ha, ?_⟩
    intro S
    refine ⟨hc, ?_⟩
    intro L hL
    have hb (F q : ℕ) (hf : ∀ i, F ≤ Y i) :=
      projected w a B L F q K S Y ha hpositive hL hf hper hodd hrow hneq hcap
    refine ⟨?_, (hb 0 1 (fun _ => Nat.zero_le _)).2⟩
    intro F q hf
    rw [hXY] at hf
    unfold count
    apply le_trans (Finset.card_le_card ?_) (hb F q hf).1
    intro b hmem
    simp only [Finset.mem_filter] at hmem ⊢
    exact hmem

theorem solution (w : List ℕ)
    (hpositive : ∀ e ∈ w, 0 < e)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3^w.length < 2^w.sum) :
    let p := w.length
    let H := w.sum
    let D := 2^H - 3^p
    let G := Nat.gcd D (syracuseAffineConstant w)
    let K := D / G
    let X := fun i : ℕ => syracuseAffineConstant (w.rotate i) / G
    let I := Finset.range p
    let count := fun V : ℕ → Prop => (@Finset.filter ℕ V (fun i => Classical.propDecidable (V i)) I).card
    let A := fun L b : ℕ => (w.rotate b).take L
    let P := fun L : ℕ => (I.image (A L)).card
    let E := fun b j : ℕ => ∑ i ∈ Finset.range j, w.getD ((b+i)%p) 0
    let Z := fun L b j : ℕ => 2^(E b L - E b j + 1) * 3^j
    (∀ L ≤ p, ∀ t : ℕ, 0 < t → t < p →
      let g := Nat.gcd t p
      let d := (I.filter fun i => w.getD (i%p) 0 ≠ w.getD ((i+t)%p) 0).card
      let m := (I.filter fun b => A L b ≠ A L (b+t)).card
      P L ≤ (g-L) + m ∧ m ≤ L*d) ∧
    (∀ L ≤ p, ∀ F q : ℕ, (∀ i, F ≤ X i) →
      count (fun b => ∃ j ∈ Finset.range (L+1),
        X (b+j) < F + q * Z L b j) ≤ q * P L ∧
      count (fun b => ∃ j ∈ Finset.range (L+1),
        X (b+j) < F + q * 2^(L+1)) ≤ q * P L ∧
      (I.filter (fun b => X b < F + q * (2 * 3^L))).card ≤ q * P L) ∧
    (2^H ≤ 2 * 3^p →
      let l := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then l+25 else if p < 2^39 then l+43 else 177+76*l)
      ∃ a < p,
        let S := fun r : ℕ => ((w.rotate a).take r).sum
        (∀ r ≤ p, p*S r ≤ r*H) ∧
        ∀ L ≤ p,
          (∀ F q : ℕ, (∀ i, F ≤ X i) →
            count (fun b => ∃ j ∈ Finset.range (L+1),
              let r := (b+j+p-a)%p
              2^B * 3^r < 2^S r * (F + q * Z L b j)) ≤ q * P L) ∧
          (I.filter (fun r => 2^B * 3^r < 2^(S r+1) * 3^L)).card ≤ P L) :=
  syracuse_primitive_word_low_windows w hpositive hprimitive hgap
