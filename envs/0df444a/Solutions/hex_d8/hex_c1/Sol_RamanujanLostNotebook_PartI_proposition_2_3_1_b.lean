-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.proposition_2_3_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:40.080279+00:00
-- url     : https://prove2.me/submissions/74cc1eee-4b95-4c55-bbc4-2215a4f6ef6b

import Definitions.hex_07.hex_8e.Def_RamanujanLostNotebook_PartI_ch02_ch02A1
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_75.hex_0e.Def_RNotes_Upstream_RogersRamanujanSecond
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.proposition_2_3_1_b`

Title: Positive quadratic-root evaluation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Proposition 2.3.1, p. 69.
Follows from: only in part, from `RNotes.PartI.Chapter01.Entry_1_3_1_Products.reciprocal_identity`. Node: S(q) = sqrt(((A1-1)/2)^2+1) - (A1-1)/2 (i.e. 1/S - S = A1 - 1). rnote has no real statement of this signed first-power relation (searched Chapter02/03: only the fifth-power version `SignedCMPairs.signed_quintic`); the underlying complex identity eulerFunction r = eulerFunction (r^25) * (1/U(r^5) - r - r^2 U(r^5)) is `reciprocal_identity`, which at real r<0 would
give it. Confidence low.
Difference: rnote has only the complex product identity `reciprocal_identity` (‖r‖<1); the signed real statement for S(q) = -R(-q), the passage r -> -r, the bridge S = -R(-q) and the radical solving are all missing
Difference: node uses `ch02SReal`, the real part of `r * rrH(-q) / rrG(-q)` with positive fifth root r; rnote `S q` is the limUnder of `srApprox q`
Difference: node `ch02A1 n = exp(pi sqrt n/5) * ch02FReal(-exp(-pi sqrt n/5)) / ch02FReal(-exp(-5 pi sqrt n))` has negative nome; rnote `f x = qPochR (-x) (-x)` has the matching form, relation unchecked
Difference: extra conjuncts in the node: nonvanishing of `rrG (-q)` and `ch02FReal (...)`, `0 ≤ n`, radicand `≥ 0`
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter01.Entry_1_3_1_Products

private theorem p231_pos (a q : ℝ) (ha : |a| < 1) (hq : |q| < 1) :
    0 < (RNotes.qPochhammerInfinity (a : ℂ) (q : ℂ)).re ∧
    (RNotes.qPochhammerInfinity (a : ℂ) (q : ℂ)).im = 0 := by
  have hqn : ‖(q : ℂ)‖ < 1 := by simpa using hq
  have han : ‖(a : ℂ)‖ < 1 := by simpa using ha
  have hp := RNotes.qPochhammer_converges (a : ℂ) (q : ℂ) hqn
  change HasProd _ _ at hp
  have ht := hp.tendsto_prod_nat
  let P : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, (1-a*q^k)
  have he (n : ℕ) : (∏ k ∈ Finset.range n,
      RNotes.qPochhammerFactor (a : ℂ) (q : ℂ) k) = (P n : ℂ) := by
    simp [P, RNotes.qPochhammerFactor]
  have ht' : Tendsto (fun n : ℕ => (P n : ℂ)) atTop
      (𝓝 (RNotes.qPochhammerInfinity (a : ℂ) (q : ℂ))) := by
    simpa only [he] using ht
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht'
  have hi := Complex.continuous_im.continuousAt.tendsto.comp ht'
  have hr' : Tendsto P atTop (𝓝 (RNotes.qPochhammerInfinity (a : ℂ) (q : ℂ)).re) := by
    simpa [Function.comp_def] using hr
  have hi' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
      (𝓝 (RNotes.qPochhammerInfinity (a : ℂ) (q : ℂ)).im) := by
    simpa [Function.comp_def] using hi
  have him : (RNotes.qPochhammerInfinity (a : ℂ) (q : ℂ)).im = 0 :=
    tendsto_nhds_unique hi' tendsto_const_nhds
  have hnon : 0 ≤ (RNotes.qPochhammerInfinity (a : ℂ) (q : ℂ)).re := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hr'
    filter_upwards with n
    apply Finset.prod_nonneg
    intro k hk
    have hh : |a*q^k| < 1 := by
      rw [abs_mul, abs_pow]
      calc
        |a| * |q|^k ≤ |a| * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (abs_nonneg q) hq.le) (abs_nonneg a)
        _ < 1 := by simpa using ha
    linarith [(abs_lt.mp hh).2]
  have hn := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ han hqn
  refine ⟨lt_of_le_of_ne hnon (Ne.symm ?_), him⟩
  intro hz
  apply hn
  apply Complex.ext <;> simp [hz, him]


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
theorem solution (n : ℚ) (hn : 0 < n) :
    let A1 : ℝ := ch02A1 ((n : ℝ));
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((n : ℝ))))) : ℂ))) ≠ 0 ∧
    (ch02FReal ((-Real.exp ((-5 * (Real.sqrt ((n : ℝ)) * Real.pi)))))) ≠ 0 ∧
    0 ≤ ((n : ℝ)) ∧
    0 ≤ ((((((A1 ^ 1) - 1) / 2) * (((A1 ^ 1) - 1) / 2)) + 1)) ∧
    (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((n : ℝ))))) ^ 1) =
      (Real.sqrt ((((((A1 ^ 1) - 1) / 2) * (((A1 ^ 1) - 1) / 2)) + 1)) - (((A1 ^ 1) - 1) / 2)) := by
  classical
  let x : ℝ := Real.exp (-Real.pi * Real.sqrt (n : ℝ) / 5)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by
    dsimp [x]
    apply Real.exp_lt_one_iff.mpr
    have := Real.sqrt_pos.2 hnR
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos this]
  have hx5 : x^5 = Real.exp (-Real.pi * Real.sqrt (n : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [x]
    ring
  have hx25 : x^25 = Real.exp (-5 * (Real.sqrt (n : ℝ) * Real.pi)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [x]
    ring
  let r : ℂ := -(x : ℂ)
  have hr : ‖r‖ < 1 := by simpa [r, abs_of_pos hx] using hx1
  have hr0 : r ≠ 0 := by simp [r, hx.ne']
  let z : ℂ := r^5
  have hz : ‖z‖ < 1 := norm_power_lt_one r hr 5 (by decide)
  have hz0 : z ≠ 0 := pow_ne_zero _ hr0
  have hzreal : z = ((-x^5 : ℝ) : ℂ) := by
    dsimp [z,r]
    push_cast
    ring
  have hfin (q : ℂ) (m : ℕ) : qPoch q q m = RNotes.Upstream.finiteQPochhammer q m := by
    induction m with
    | zero => simp [qPoch, RNotes.Upstream.finiteQPochhammer, RNotesQseries.qPochhammer, RNotesQseries.qPoch]
    | succ m ih =>
      simp only [qPoch, Finset.prod_range_succ] at ih ⊢
      change _ = RNotesQseries.qPochhammer q (Nat.succ m)
      change (∏ k ∈ Finset.range m, (1 - q * q ^ k)) =
        RNotesQseries.qPochhammer q m at ih
      rw [RNotesQseries.qPochhammer_succ, ← ih]
      rw [pow_succ']
  have hG : rrG z * residueProduct z 1 * residueProduct z 4 = 1 := by
    have hh := RNotes.Upstream.rogersRamanujan_first z hz hz0
    rw [RNotes.Upstream.rogersRamanujanFirstSeries_eq_tsum,
      RNotes.Upstream.modFiveProduct_eq_qPochhammer,
      RNotes.Upstream.modFiveProduct_eq_qPochhammer] at hh
    simpa [rrG, hfin, pow_two, residueProduct] using hh
  have hH : rrH z * residueProduct z 2 * residueProduct z 3 = 1 := by
    have hh := RNotes.Upstream.rogersRamanujan_second z hz hz0
    rw [RNotes.Upstream.rogersRamanujanSecondSeries_eq_tsum,
      RNotes.Upstream.modFiveProduct_eq_qPochhammer,
      RNotes.Upstream.modFiveProduct_eq_qPochhammer] at hh
    simpa [rrH, hfin, residueProduct] using hh
  have hG0 : rrG z ≠ 0 := by intro h; simp [h] at hG
  have hH0 : rrH z ≠ 0 := by intro h; simp [h] at hH
  have hU : U z = rrH z / rrG z := by
    unfold U
    have h2 := residueProduct_ne_zero z hz 2 (by decide)
    have h3 := residueProduct_ne_zero z hz 3 (by decide)
    field_simp [hG0,h2,h3]
    linear_combination hG - hH
  have hres (k : ℕ) (hk : k ≠ 0) :
      0 < (residueProduct z k).re ∧ (residueProduct z k).im = 0 := by
    have h1 := norm_power_lt_one z hz k hk
    have h5 := norm_power_lt_one z hz 5 (by decide)
    rw [hzreal, ← Complex.ofReal_pow] at h1 h5
    unfold residueProduct
    rw [hzreal, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
    exact p231_pos _ _ (by simpa using h1) (by simpa using h5)
  have hc (k : ℕ) (hk : k ≠ 0) :
      residueProduct z k = ((residueProduct z k).re : ℂ) := by
    apply Complex.ext <;> simp [(hres k hk).2]
  let u : ℝ := ((residueProduct z 1).re * (residueProduct z 4).re) /
    ((residueProduct z 2).re * (residueProduct z 3).re)
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (mul_pos (hres 1 (by decide)).1 (hres 4 (by decide)).1)
      (mul_pos (hres 2 (by decide)).1 (hres 3 (by decide)).1)
  have huc : U z = (u : ℂ) := by
    unfold U u
    push_cast
    rw [← hc 1 (by decide), ← hc 4 (by decide), ← hc 2 (by decide), ← hc 3 (by decide)]
  have he (y : ℝ) : eulerF (y : ℂ) = RNotes.eulerFunction (y : ℂ) := rfl
  have hE (y : ℝ) (hy : |y| < 1) :
      0 < ch02FReal y ∧ RNotes.eulerFunction (y : ℂ) = (ch02FReal y : ℂ) := by
    have hh := p231_pos y y hy hy
    unfold ch02FReal
    rw [he]
    refine ⟨hh.1, Complex.ext (by simp) ?_⟩
    change (RNotes.qPochhammerInfinity (y : ℂ) (y : ℂ)).im = 0
    exact hh.2
  have hy : |-x| < 1 := by simpa [abs_of_pos hx] using hx1
  have hy25 : |-(x^25)| < 1 := by
    rw [abs_neg, abs_of_nonneg (pow_nonneg hx.le _)]
    exact pow_lt_one₀ hx.le hx1 (by decide)
  have hrec := reciprocal_identity r hr
  have hr25 : r^25 = ((-x^25 : ℝ) : ℂ) := by dsimp [r]; push_cast; ring
  rw [show r^5 = z by rfl, huc, hr25, show r = ((-x : ℝ) : ℂ) by simp [r],
    (hE _ hy).2, (hE _ hy25).2] at hrec
  have hreal : ch02FReal (-x) = ch02FReal (-x^25) * (1/u+x-x^2*u) := by
    have hh : ch02FReal (-x) = ch02FReal (-x^25) * (1/u - (-x) - (-x)^2*u) := by
      exact_mod_cast hrec
    simpa only [sub_neg_eq_add, neg_sq] using hh
  have hA : ch02A1 (n : ℝ) = 1/x * ch02FReal (-x) / ch02FReal (-x^25) := by
    unfold ch02A1
    have hh : Real.exp (-5 * Real.pi * Real.sqrt (n : ℝ)) =
        Real.exp (-5 * (Real.sqrt (n : ℝ) * Real.pi)) := by congr 1; ring
    rw [hh, ← hx25]
    change Real.exp (Real.pi * Real.sqrt (n : ℝ) / 5) * ch02FReal (-x) / _ = _
    rw [show Real.exp (Real.pi * Real.sqrt (n : ℝ) / 5) = 1/x by
      dsimp [x]
      rw [one_div, ← Real.exp_neg]
      congr 1
      ring]
  have hS : ch02SReal (x^5) = x*u := by
    have hroot : Real.rpow (x^5) (1/5 : ℝ) = x := by
      rw [← Real.rpow_natCast]
      change (x ^ (5 : ℝ)) ^ (1/5 : ℝ) = x
      rw [← Real.rpow_mul hx.le]
      norm_num
    unfold ch02SReal ch02S
    rw [hroot, show -(↑(x^5) : ℂ) = z by rw [hzreal]; push_cast; ring]
    rw [mul_div_assoc, ← hU, huc]
    simp
  have hF0 := (hE _ hy25).1.ne'
  have hrel : ch02A1 (n : ℝ) - 1 = 1/(x*u) - x*u := by
    rw [hA, hreal]
    field_simp [hx.ne', hu.ne', hF0]
    <;> ring
  let A := (ch02A1 (n : ℝ)-1)/2
  have hs : 0 < x*u := mul_pos hx hu
  have hsq : (x*u+A)^2 = A*A+1 := by
    have hh := hrel
    field_simp [hs.ne'] at hh
    dsimp [A]
    nlinarith
  have hpos : 0 ≤ x*u+A := by
    dsimp [A]
    rw [show ch02A1 (n : ℝ) = 1/(x*u)-x*u+1 by linarith only [hrel]]
    have := one_div_pos.mpr hs
    linarith
  have hsqrt : Real.sqrt (A*A+1) = x*u+A := by
    rw [← hsq, Real.sqrt_sq hpos]
  dsimp only
  simp only [pow_one]
  rw [← hx5, ← hx25, hS]
  refine ⟨?_, hF0, hnR.le, by nlinarith [sq_nonneg A], ?_⟩
  · simpa [hzreal] using hG0
  · change x*u = Real.sqrt (A*A+1)-A
    rw [hsqrt]
    ring
