-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_7_3_2_least
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:56:23.455175+00:00
-- url     : https://prove2.me/submissions/e70808e1-eeec-4d51-9a10-4d433bfc6441

import Definitions.hex_0a.hex_42.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi4
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_b9.hex_28.Def_RamanujanLostNotebook_PartI_ch07_ch07LeastTerm
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_be.hex_b2.Def_RNotes_PartI_Chapter07_Entry_7_3_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_3_2_least`

Title: Least even-indexed term.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.3.2, p. 190, eq. (7.3.13).
Follows from: nothing in rnote. `RNotes.PartI.Chapter07.Entry_7_3_2.part02TranscriptionStatus` is a String recording that (7.3.13) is not yet transcribed (the source treats the index ν continuously); there is no Prop and no theorem for the least-term claim.
Difference: rnote does not prove this node; it must be proved directly from `ch07Coefficient 4 ch07Chi4`, whose only rnote input is the analogue `RNotes.PartI.Chapter07.Entry_7_3_2.coefficient` (same formula, different zeta and L series, see `entry_7_3_2_a2`).
Difference: the platform reads the least term as the infimum `ch07LeastTerm` over even indices 2n+2 only, asserts positivity and attainment for every x > 0, and states the asymptotic as a ratio tending to 1 as x tends to 0 from the right; none of these choices is in rnote.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

private theorem least_invpow_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℕ) :
    1 / b ^ s ≤ 1 / a ^ s :=
  one_div_le_one_div_of_le (pow_pos ha _) (pow_le_pow_left₀ ha.le hab _)

private theorem least_zeta_summable (s : ℕ) (hs : 1 < s) :
    Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ s) := by
  exact (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr hs)

private theorem least_zeta_tail_summable (s : ℕ) (hs : 1 < s) :
    Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ s) := by
  exact (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.mpr hs)

private theorem least_zeta_split (s : ℕ) (hs : 1 < s) :
    ch07Zeta s = 1 + ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) ^ s := by
  unfold ch07Zeta
  have h := (least_zeta_summable s hs).tsum_eq_zero_add
  simpa [Nat.add_assoc] using h

private theorem least_zeta_lower (s : ℕ) (hs : 1 < s) :
    1 + 1 / (2 : ℝ) ^ s ≤ ch07Zeta s := by
  rw [least_zeta_split s hs]
  apply add_le_add_right
  have h := (least_zeta_tail_summable s hs).le_tsum 0 (fun n _ => by positivity)
  simpa using h

private theorem least_zeta_upper (s : ℕ) (hs : 2 ≤ s) :
    ch07Zeta s ≤ 1 + (1 / 2 : ℝ) ^ (s - 2) * ch07Zeta 2 := by
  have hs' : 1 < s := by omega
  have hc (n : ℕ) :
      1 / ((n + 2 : ℕ) : ℝ) ^ s ≤
        (1 / 2 : ℝ) ^ (s - 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    let a : ℝ := (n + 2 : ℕ)
    let b : ℝ := (n + 1 : ℕ)
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hab : b ≤ a := by dsimp [a, b]; push_cast; linarith
    have ha2 : (2 : ℝ) ≤ a := by
      dsimp [a]
      push_cast
      linarith [show 0 ≤ (n : ℝ) by positivity]
    have h1 := least_invpow_le (by norm_num : (0 : ℝ) < 2) ha2 (s - 2)
    have h2 := least_invpow_le hb hab 2
    change 1 / a ^ s ≤ (1 / 2 : ℝ) ^ (s - 2) * (1 / b ^ 2)
    calc
      1 / a ^ s = (1 / a ^ (s - 2)) * (1 / a ^ 2) := by
        have he : s - 2 + 2 = s := by omega
        have hpow : a ^ s = a ^ (s - 2) * a ^ 2 := by
          rw [← pow_add, he]
        rw [hpow]
        field_simp <;> ring
      _ ≤ (1 / (2 : ℝ) ^ (s - 2)) * (1 / b ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by rw [div_pow, one_pow]
  have hsum := Summable.tsum_le_tsum hc (least_zeta_tail_summable s hs')
    ((least_zeta_summable 2 (by decide)).mul_left ((1 / 2 : ℝ) ^ (s - 2)))
  rw [least_zeta_split s hs']
  apply add_le_add_right
  simpa only [tsum_mul_left, ch07Zeta] using hsum

private theorem least_L_block (s m : ℕ) :
    ch07LTerm 4 ch07Chi4 s m =
      1 / ((4 * m + 1 : ℕ) : ℝ) ^ s -
        1 / ((4 * m + 3 : ℕ) : ℝ) ^ s := by
  have h1 : 4 * m + 1 ≠ 0 := by omega
  have h3 : 4 * m + 3 ≠ 0 := by omega
  norm_num [ch07LTerm, Finset.sum_range_succ, ch07Chi4, h1, h3, sub_eq_add_neg,
    neg_div] <;> ring

private theorem least_L_block_nonneg (s m : ℕ) :
    0 ≤ ch07LTerm 4 ch07Chi4 s m := by
  rw [least_L_block]
  apply sub_nonneg.mpr
  apply least_invpow_le (by positivity)
  push_cast
  linarith

private theorem least_L_block_upper (s m : ℕ) :
    ch07LTerm 4 ch07Chi4 s m ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ s := by
  rw [least_L_block]
  calc
    _ ≤ 1 / ((4 * m + 1 : ℕ) : ℝ) ^ s := sub_le_self _ (by positivity)
    _ ≤ _ := by
      apply least_invpow_le (by positivity)
      push_cast
      have hm : 0 ≤ (m : ℝ) := by positivity
      linarith

private theorem least_L_summable (s : ℕ) (hs : 1 < s) :
    Summable (ch07LTerm 4 ch07Chi4 s) :=
  (least_zeta_summable s hs).of_nonneg_of_le
    (least_L_block_nonneg s) (least_L_block_upper s)

private theorem least_L_lower (s : ℕ) (hs : 1 < s) :
    1 - 1 / (3 : ℝ) ^ s ≤ ch07L 4 ch07Chi4 s := by
  have h := (least_L_summable s hs).le_tsum 0 (fun m _ => least_L_block_nonneg s m)
  rw [least_L_block] at h
  simpa [ch07L] using h

private theorem least_L_upper (s : ℕ) (hs : 1 < s) :
    ch07L 4 ch07Chi4 s ≤ ch07Zeta s := by
  exact Summable.tsum_le_tsum (least_L_block_upper s)
    (least_L_summable s hs) (least_zeta_summable s hs)

private theorem least_zeta_limit : Tendsto ch07Zeta atTop (nhds 1) := by
  have ht : Tendsto (fun s : ℕ => s - 2) atTop atTop :=
    tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b + 2, fun s hs => by omega⟩)
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp ht
  have hu : Tendsto (fun s : ℕ => 1 + (1 / 2 : ℝ) ^ (s - 2) * ch07Zeta 2)
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.add (hp.mul_const (ch07Zeta 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with s hs
    have hnon : 0 ≤ 1 / (2 : ℝ) ^ s := by positivity
    have hle : (1 : ℝ) ≤ 1 + 1 / (2 : ℝ) ^ s := by linarith
    exact hle.trans (least_zeta_lower s (by omega))
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with s hs
    exact least_zeta_upper s hs

private theorem least_L_limit : Tendsto (ch07L 4 ch07Chi4) atTop (nhds 1) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have hl : Tendsto (fun s : ℕ => 1 - 1 / (3 : ℝ) ^ s) atTop (nhds 1) := by
    simpa [div_pow, one_pow] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl least_zeta_limit ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with s hs
    exact least_L_lower s (by omega)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with s hs
    exact least_L_upper s (by omega)

private noncomputable def leastWeight (n : ℕ) : ℝ :=
  ch07Zeta (2 * n + 2) * ch07L 4 ch07Chi4 (2 * n + 2 + 1)

private theorem leastWeight_ge_one (n : ℕ) : 1 ≤ leastWeight n := by
  let s : ℕ := 2 * n + 2
  let a : ℝ := 1 / (2 : ℝ) ^ s
  let b : ℝ := 1 / (3 : ℝ) ^ (s + 1)
  have hs : 1 < s := by dsimp [s]; omega
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ s)).2
    rw [one_mul]
    simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) s)
  have hb : b ≤ a / 2 := by
    have hp : (2 : ℝ) ^ s ≤ (3 : ℝ) ^ s :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) s
    have hp' : 2 * (2 : ℝ) ^ s ≤ (3 : ℝ) ^ (s + 1) := by
      calc
        2 * (2 : ℝ) ^ s ≤ 2 * (3 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
        _ ≤ 3 * (3 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (3 : ℝ) ^ (s + 1) := (pow_succ' (3 : ℝ) s).symm
    calc
      b ≤ 1 / (2 * (2 : ℝ) ^ s) :=
        one_div_le_one_div_of_le (by positivity) hp'
      _ = a / 2 := by dsimp [a]; field_simp <;> ring
  have haux : (1 + a) * b ≤ a := by
    calc
      (1 + a) * b ≤ (1 + a) * (a / 2) := mul_le_mul_of_nonneg_left hb (by linarith)
      _ ≤ a := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  have hprod : 1 ≤ (1 + a) * (1 - b) := by nlinarith
  have hz : 1 + a ≤ ch07Zeta s := least_zeta_lower s hs
  have hL : 1 - b ≤ ch07L 4 ch07Chi4 (s + 1) := least_L_lower _ (by omega)
  change 1 ≤ ch07Zeta s * ch07L 4 ch07Chi4 (s + 1)
  exact hprod.trans (mul_le_mul hz hL (by linarith) (by linarith))

private theorem leastWeight_limit : Tendsto leastWeight atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ => 2 * n + 2) atTop atTop :=
    tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b, fun n hn => by omega⟩)
  have h2 : Tendsto (fun n : ℕ => 2 * n + 2 + 1) atTop atTop :=
    tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b, fun n hn => by omega⟩)
  change Tendsto (fun n : ℕ =>
    ch07Zeta (2 * n + 2) * ch07L 4 ch07Chi4 (2 * n + 2 + 1)) atTop (nhds 1)
  simpa [Function.comp_def] using
    ((least_zeta_limit.comp h1).mul (least_L_limit.comp h2))

private noncomputable def leastBase (y : ℝ) (n : ℕ) : ℝ :=
  ((2 * n + 1).factorial : ℝ) * y ^ (2 * n + 2)

private noncomputable def leastScale (y : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * y) * Real.exp (-1 / y)

private theorem leastBase_pos {y : ℝ} (hy : 0 < y) (n : ℕ) : 0 < leastBase y n := by
  unfold leastBase
  have h : 0 < ((2 * n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * n + 1)
  positivity

private theorem leastScale_pos {y : ℝ} (hy : 0 < y) : 0 < leastScale y := by
  unfold leastScale
  positivity

private theorem leastBase_step (y : ℝ) (n : ℕ) :
    leastBase y (n + 1) =
      leastBase y n * ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) * y ^ 2) := by
  unfold leastBase
  have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
  have h2 : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
  rw [h1, Nat.factorial_succ, Nat.factorial_succ, h2, pow_add]
  push_cast
  ring

private theorem leastBase_grows {y : ℝ} (hy : 0 < y) :
    Tendsto (leastBase y) atTop atTop := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / y)
  have hNy : 2 < (N : ℝ) * y := (div_lt_iff₀ hy).1 hN
  have hstep (n : ℕ) : 2 * leastBase y (n + N) ≤ leastBase y (n + 1 + N) := by
    have hcast : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ n + N by omega)
    have hycast := mul_le_mul_of_nonneg_right hcast hy.le
    have hnon : 0 ≤ ((n + N : ℕ) : ℝ) := by positivity
    have hleft : 2 ≤ (2 * ((n + N : ℕ) : ℝ) + 2) * y := by
      nlinarith
    have hright : 1 ≤ (2 * ((n + N : ℕ) : ℝ) + 3) * y := by linarith
    have hf : 2 ≤ (2 * ((n + N : ℕ) : ℝ) + 2) *
        (2 * ((n + N : ℕ) : ℝ) + 3) * y ^ 2 := by
      calc
        (2 : ℝ) = 2 * 1 := by ring
        _ ≤ ((2 * ((n + N : ℕ) : ℝ) + 2) * y) *
            ((2 * ((n + N : ℕ) : ℝ) + 3) * y) :=
          mul_le_mul hleft hright (by norm_num) (by positivity)
        _ = _ := by ring
    rw [show n + 1 + N = (n + N) + 1 by omega, leastBase_step]
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hf (leastBase_pos hy (n + N)).le)
  have h : Tendsto (fun n : ℕ => leastBase y (n + N)) atTop atTop :=
    tendsto_atTop_of_geom_le (leastBase_pos hy (0 + N)) (by norm_num) hstep
  exact (Filter.tendsto_add_atTop_iff_nat N).1 h

private theorem least_exists_min {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ∃ n : ℕ, ∀ m : ℕ, f n ≤ f m := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hf (f 0))
  obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image (Finset.range (N + 1)) f
    (show (Finset.range (N + 1)).Nonempty from ⟨0, by simp⟩)
  refine ⟨n, fun m => ?_⟩
  by_cases hm : m ∈ Finset.range (N + 1)
  · exact hmin m hm
  · have hNm : N ≤ m := by
      simp only [Finset.mem_range, not_lt] at hm
      omega
    exact (hmin 0 (by simp)).trans (hN m hNm)

private noncomputable def leastIndex (y : ℝ) : ℕ :=
  if hy : 0 < y then Classical.choose (least_exists_min (leastBase_grows hy)) else 0

private theorem leastIndex_min {y : ℝ} (hy : 0 < y) (n : ℕ) :
    leastBase y (leastIndex y) ≤ leastBase y n := by
  rw [leastIndex, dif_pos hy]
  exact Classical.choose_spec (least_exists_min (leastBase_grows hy)) n

private theorem least_min_location {y : ℝ} (hy : 0 < y) (n : ℕ)
    (hn : ∀ j : ℕ, leastBase y n ≤ leastBase y j) :
    1 - 2 * y ≤ ((2 * n + 1 : ℕ) : ℝ) * y ∧
      ((2 * n + 1 : ℕ) : ℝ) * y ≤ 1 + y := by
  have hnext := hn (n + 1)
  rw [leastBase_step] at hnext
  have hf : 1 ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) * y ^ 2 := by
    by_contra! hbad
    have hlt := mul_lt_mul_of_pos_left hbad (leastBase_pos hy n)
    rw [mul_one] at hlt
    exact (not_lt_of_ge hnext) hlt
  have hlarge : 1 ≤ (2 * (n : ℝ) + 3) * y := by
    by_contra! hbad
    have hbad' : (2 * (n : ℝ) + 2) * y < 1 := by linarith
    have hlt : ((2 * (n : ℝ) + 2) * y) * ((2 * (n : ℝ) + 3) * y) <
        (1 : ℝ) * 1 :=
      mul_lt_mul hbad' hbad.le (by positivity) (by norm_num)
    nlinarith
  constructor
  · push_cast
    linarith
  · cases n with
    | zero => norm_num
    | succ j =>
      have hprev := hn j
      rw [leastBase_step] at hprev
      have hf' : (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 3) * y ^ 2 ≤ 1 := by
        by_contra! hbad
        have hlt := mul_lt_mul_of_pos_left hbad (leastBase_pos hy j)
        rw [mul_one] at hlt
        exact (not_lt_of_ge hprev) hlt
      have hsmall : (2 * (j : ℝ) + 2) * y ≤ 1 := by
        by_contra! hbad
        have hbad' : 1 < (2 * (j : ℝ) + 3) * y := by linarith
        have hlt : (1 : ℝ) * 1 <
            ((2 * (j : ℝ) + 2) * y) * ((2 * (j : ℝ) + 3) * y) :=
          mul_lt_mul hbad hbad'.le (by norm_num) (by positivity)
        nlinarith
      push_cast
      linarith

private theorem least_exponent_bound {y m : ℝ} (hy : 0 < y) (hm : 0 < m)
    (hl : 1 - 2 * y ≤ m * y) (hu : m * y ≤ 1 + y) :
    0 ≤ m * Real.log (m * y) - m + 1 / y ∧
      m * Real.log (m * y) - m + 1 / y ≤ 4 * y := by
  have hz : 0 < m * y := mul_pos hm hy
  have hlow := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hz) hm.le
  have hupp := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) hm.le
  have hi : m * (m * y)⁻¹ = 1 / y := by
    field_simp [hm.ne', hy.ne']
  have hsquare : (m * y - 1) ^ 2 ≤ (2 * y) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * y - (m * y - 1) by linarith)
      (show 0 ≤ 2 * y + (m * y - 1) by linarith)]
  constructor
  · rw [mul_sub, mul_one, hi] at hlow
    linarith
  · calc
      _ ≤ m * (m * y - 1) - m + 1 / y := by linarith
      _ = (m * y - 1) ^ 2 / y := by field_simp [hy.ne']; ring
      _ ≤ (2 * y) ^ 2 / y := div_le_div_of_nonneg_right hsquare hy.le
      _ = 4 * y := by field_simp [hy.ne']; ring

private theorem leastBase_ratio {y : ℝ} (hy : 0 < y) (n : ℕ) :
    leastBase y n / leastScale y =
      Stirling.stirlingSeq (2 * n + 1) / Real.sqrt Real.pi *
        Real.sqrt (((2 * n + 1 : ℕ) : ℝ) * y) *
        Real.exp (((2 * n + 1 : ℕ) : ℝ) *
          Real.log (((2 * n + 1 : ℕ) : ℝ) * y) -
          ((2 * n + 1 : ℕ) : ℝ) + 1 / y) := by
  let m : ℕ := 2 * n + 1
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  change (m.factorial : ℝ) * y ^ (m + 1) /
      (Real.sqrt (2 * Real.pi * y) * Real.exp (-1 / y)) = _
  change _ = Stirling.stirlingSeq m / Real.sqrt Real.pi * Real.sqrt ((m : ℝ) * y) *
    Real.exp ((m : ℝ) * Real.log ((m : ℝ) * y) - (m : ℝ) + 1 / y)
  have hfact : (m.factorial : ℝ) =
      Stirling.stirlingSeq m * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    unfold Stirling.stirlingSeq
    exact (div_mul_cancel₀ _ (by positivity)).symm
  have hex : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    calc
      _ = Real.exp ((m : ℝ) * 1) := by rw [mul_one]
      _ = _ := by rw [Real.exp_nat_mul]
  have hpower : Real.exp ((m : ℝ) * Real.log ((m : ℝ) * y) - (m : ℝ)) =
      ((m : ℝ) / Real.exp 1) ^ m * y ^ m := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (mul_pos hm hy), hex, div_pow, mul_pow]
    ring
  have hroot : Real.sqrt (2 * Real.pi * y) * Real.sqrt ((m : ℝ) * y) =
      Real.sqrt Real.pi * Real.sqrt (2 * (m : ℝ)) * y := by
    calc
      _ = Real.sqrt ((2 * Real.pi * y) * ((m : ℝ) * y)) :=
        (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((Real.pi * (2 * (m : ℝ))) * y ^ 2) := by congr 1; ring
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * (2 * (m : ℝ))),
          Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hy.le]
  have hrat : Real.sqrt (2 * (m : ℝ)) * y / Real.sqrt (2 * Real.pi * y) =
      Real.sqrt ((m : ℝ) * y) / Real.sqrt Real.pi := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    linear_combination -hroot
  calc
    _ = (Stirling.stirlingSeq m * (Real.sqrt (2 * (m : ℝ)) * y) *
          Real.exp ((m : ℝ) * Real.log ((m : ℝ) * y) - (m : ℝ))) /
        (Real.sqrt (2 * Real.pi * y) * Real.exp (-1 / y)) := by
      rw [hfact, pow_succ, hpower]
      ring
    _ = Stirling.stirlingSeq m *
        (Real.sqrt (2 * (m : ℝ)) * y / Real.sqrt (2 * Real.pi * y)) *
        (Real.exp ((m : ℝ) * Real.log ((m : ℝ) * y) - (m : ℝ)) /
          Real.exp (-1 / y)) := by
      field_simp <;> ring
    _ = _ := by
      rw [hrat, ← Real.exp_sub]
      have he : (m : ℝ) * Real.log ((m : ℝ) * y) - (m : ℝ) - (-1 / y) =
          (m : ℝ) * Real.log ((m : ℝ) * y) - (m : ℝ) + 1 / y := by ring
      rw [he]
      ring

private theorem least_index_limit {l : Filter ℝ} (hpos : ∀ᶠ y in l, 0 < y)
    (hzero : Tendsto (fun y : ℝ => y) l (nhds 0)) :
    Tendsto leastIndex l atTop := by
  refine tendsto_atTop.2 (fun N => ?_)
  have hsmall : ∀ᶠ y in l, y < 1 / (2 * (N : ℝ) + 3) :=
    (tendsto_order.1 hzero).2 _ (by positivity)
  filter_upwards [hpos, hsmall] with y hy hys
  have hb := (least_min_location hy (leastIndex y) (leastIndex_min hy)).1
  by_contra! hbad
  have hcast : (leastIndex y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbad.le
  have hmul := mul_le_mul_of_nonneg_right hcast hy.le
  have hys' := (lt_div_iff₀ (by positivity : 0 < 2 * (N : ℝ) + 3)).1 hys
  push_cast at hb
  nlinarith

private theorem leastBase_normalized {l : Filter ℝ} (hpos : ∀ᶠ y in l, 0 < y)
    (hzero : Tendsto (fun y : ℝ => y) l (nhds 0)) :
    Tendsto (fun y => leastBase y (leastIndex y) / leastScale y) l (nhds 1) := by
  let m : ℝ → ℕ := fun y => 2 * leastIndex y + 1
  let z : ℝ → ℝ := fun y => (m y : ℝ) * y
  let e : ℝ → ℝ := fun y => (m y : ℝ) * Real.log (z y) - (m y : ℝ) + 1 / y
  have hm : Tendsto m l atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [tendsto_atTop.1 (least_index_limit hpos hzero) b] with y hy
    dsimp [m]
    omega
  have hzlo : ∀ᶠ y in l, 1 - 2 * y ≤ z y := by
    filter_upwards [hpos] with y hy
    exact (least_min_location hy (leastIndex y) (leastIndex_min hy)).1
  have hzhi : ∀ᶠ y in l, z y ≤ 1 + y := by
    filter_upwards [hpos] with y hy
    exact (least_min_location hy (leastIndex y) (leastIndex_min hy)).2
  have hzlow : Tendsto (fun y : ℝ => 1 - 2 * y) l (nhds 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) l (nhds 1)).sub
      (hzero.const_mul 2))
  have hzhigh : Tendsto (fun y : ℝ => 1 + y) l (nhds 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) l (nhds 1)).add hzero)
  have hz : Tendsto z l (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hzlow hzhigh hzlo hzhi
  have heb : ∀ᶠ y in l, 0 ≤ e y ∧ e y ≤ 4 * y := by
    filter_upwards [hpos, hzlo, hzhi] with y hy hlo hhi
    have hmp : 0 < (m y : ℝ) := by dsimp [m]; positivity
    exact least_exponent_bound hy hmp hlo hhi
  have hehigh : Tendsto (fun y : ℝ => 4 * y) l (nhds 0) := by
    simpa using hzero.const_mul (4 : ℝ)
  have he : Tendsto e l (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hehigh
      (heb.mono fun _ h => h.1) (heb.mono fun _ h => h.2)
  have hs : Tendsto (fun y => Stirling.stirlingSeq (m y)) l (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm
  have hroot : Tendsto (fun y => Real.sqrt (z y)) l (nhds 1) := by
    change Tendsto (Real.sqrt ∘ z) l (nhds 1)
    simpa only [Real.sqrt_one] using (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hz
  have hex : Tendsto (fun y => Real.exp (e y)) l (nhds 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.comp he
  have hnorm : Tendsto (fun y => Stirling.stirlingSeq (m y) / Real.sqrt Real.pi *
      Real.sqrt (z y) * Real.exp (e y)) l (nhds 1) := by
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    simpa [hpi] using (((hs.div_const (Real.sqrt Real.pi)).mul hroot).mul hex)
  apply hnorm.congr'
  filter_upwards [hpos] with y hy
  exact (leastBase_ratio hy (leastIndex y)).symm

private theorem least_term_formula (x : ℝ) (n : ℕ) :
    ch07Coefficient 4 ch07Chi4 (2 * n + 2) * x ^ (2 * n + 2) =
      (4 / Real.pi) * (leastBase (x / Real.pi ^ 2) n * leastWeight n) := by
  unfold ch07Coefficient leastBase leastWeight
  have hsqrt : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by norm_num
  rw [hsqrt, show 2 * Real.pi / 2 = Real.pi by ring]
  have hg : Real.Gamma ((2 * n + 2 : ℕ) : ℝ) = ((2 * n + 1).factorial : ℝ) := by
    have harg : ((2 * n + 2 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show 2 * n + 2 = (2 * n + 1) + 1 by omega)
    rw [harg]
    exact Real.Gamma_nat_eq_factorial (2 * n + 1)
  rw [hg, div_pow, ← pow_mul, pow_add Real.pi (2 * (2 * n + 2)) 1, pow_one]
  field_simp [Real.pi_ne_zero] <;> ring

private theorem least_term_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < ch07Coefficient 4 ch07Chi4 (2 * n + 2) * x ^ (2 * n + 2) := by
  rw [least_term_formula]
  have h1 := leastBase_pos (show 0 < x / Real.pi ^ 2 by positivity) n
  have h2 : 0 < leastWeight n := lt_of_lt_of_le zero_lt_one (leastWeight_ge_one n)
  positivity

private theorem least_term_attains {x : ℝ} (hx : 0 < x) :
    0 < ch07LeastTerm 4 ch07Chi4 x ∧
      ∃ n : ℕ, ch07LeastTerm 4 ch07Chi4 x =
        ch07Coefficient 4 ch07Chi4 (2 * n + 2) * x ^ (2 * n + 2) := by
  let y : ℝ := x / Real.pi ^ 2
  have hy : 0 < y := by dsimp [y]; positivity
  let f : ℕ → ℝ := fun n => leastBase y n * leastWeight n
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (leastBase_grows hy)
    change leastBase y n ≤ leastBase y n * leastWeight n
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (leastWeight_ge_one n) (leastBase_pos hy n).le)
  obtain ⟨n, hn⟩ := least_exists_min hf
  let g : ℕ → ℝ := fun j =>
    ch07Coefficient 4 ch07Chi4 (2 * j + 2) * x ^ (2 * j + 2)
  have hmin (j : ℕ) : g n ≤ g j := by
    dsimp [g]
    rw [least_term_formula, least_term_formula]
    exact mul_le_mul_of_nonneg_left (hn j) (by positivity)
  have hbd : BddBelow (Set.range g) := ⟨g n, by
    rintro _ ⟨j, rfl⟩
    exact hmin j⟩
  have heq : sInf (Set.range g) = g n :=
    le_antisymm (csInf_le hbd ⟨n, rfl⟩)
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hmin j))
  change 0 < sInf (Set.range g) ∧ ∃ j, sInf (Set.range g) = g j
  rw [heq]
  exact ⟨least_term_pos hx n, n, rfl⟩

private theorem least_term_bounds {x : ℝ} (hx : 0 < x) :
    (4 / Real.pi) * leastBase (x / Real.pi ^ 2) (leastIndex (x / Real.pi ^ 2)) ≤
        ch07LeastTerm 4 ch07Chi4 x ∧
      ch07LeastTerm 4 ch07Chi4 x ≤
        (4 / Real.pi) * (leastBase (x / Real.pi ^ 2) (leastIndex (x / Real.pi ^ 2)) *
          leastWeight (leastIndex (x / Real.pi ^ 2))) := by
  let y : ℝ := x / Real.pi ^ 2
  have hy : 0 < y := by dsimp [y]; positivity
  obtain ⟨_, n, hn⟩ := least_term_attains hx
  constructor
  · rw [hn, least_term_formula]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ leastBase y n := leastIndex_min hy n
      _ ≤ leastBase y n * leastWeight n := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (leastWeight_ge_one n) (leastBase_pos hy n).le)
  · change ch07LeastTerm 4 ch07Chi4 x ≤
      (4 / Real.pi) * (leastBase y (leastIndex y) * leastWeight (leastIndex y))
    rw [← least_term_formula x (leastIndex y)]
    unfold ch07LeastTerm
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (least_term_pos hx j).le
    · exact ⟨leastIndex y, rfl⟩

private theorem least_denominator {x : ℝ} (hx : 0 < x) :
    (4 : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) *
        Real.exp (-4 * Real.pi ^ 2 / ((4 : ℝ) * x)) =
      (4 / Real.pi) * leastScale (x / Real.pi ^ 2) := by
  unfold leastScale
  have hr : 2 * Real.pi * (x / Real.pi ^ 2) = 2 * x / Real.pi := by
    field_simp [Real.pi_ne_zero] <;> ring
  have he : -1 / (x / Real.pi ^ 2) = -4 * Real.pi ^ 2 / ((4 : ℝ) * x) := by
    field_simp [hx.ne', Real.pi_ne_zero] <;> ring
  rw [hr, he]
  ring


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution :
    (∀ x : ℝ, 0 < x → 0 < ch07LeastTerm 4 ch07Chi4 x ∧
      ∃ n : ℕ, ch07LeastTerm 4 ch07Chi4 x =
        ch07Coefficient 4 ch07Chi4 (2 * n + 2) * x ^ (2 * n + 2)) ∧
    Filter.Tendsto
      (fun x : ℝ => ch07LeastTerm 4 ch07Chi4 x /
        ((4 : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) *
          Real.exp (-4 * Real.pi ^ 2 / ((4 : ℝ) * x))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine ⟨fun x hx => least_term_attains hx, ?_⟩
  let l : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  let y : ℝ → ℝ := fun x => x / Real.pi ^ 2
  have hpos : ∀ᶠ x in l, 0 < x := by
    exact self_mem_nhdsWithin
  have hxzero : Tendsto (fun x : ℝ => x) l (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hyzero : Tendsto y l (nhds 0) := by
    simpa [y] using hxzero.div_const (Real.pi ^ 2)
  have hypos : ∀ᶠ x in l, 0 < y x := by
    filter_upwards [hpos] with x hx
    dsimp [y]
    positivity
  have hyfilter : Tendsto y l (nhdsWithin 0 (Set.Ioi 0)) := by
    exact tendsto_inf.2 ⟨hyzero, tendsto_principal.2 hypos⟩
  have hb0 : Tendsto (fun z : ℝ => leastBase z (leastIndex z) / leastScale z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    leastBase_normalized self_mem_nhdsWithin (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hi0 : Tendsto leastIndex (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    least_index_limit self_mem_nhdsWithin (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hb : Tendsto (fun x => leastBase (y x) (leastIndex (y x)) / leastScale (y x))
      l (nhds 1) := hb0.comp hyfilter
  have hw : Tendsto (fun x => leastWeight (leastIndex (y x))) l (nhds 1) :=
    leastWeight_limit.comp (hi0.comp hyfilter)
  have hupper : Tendsto (fun x => (leastBase (y x) (leastIndex (y x)) /
      leastScale (y x)) * leastWeight (leastIndex (y x))) l (nhds 1) := by
    simpa using hb.mul hw
  change Tendsto _ l (nhds 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hupper ?_ ?_
  · filter_upwards [hpos] with x hx
    have hs : 0 < leastScale (y x) := leastScale_pos (by dsimp [y]; positivity)
    have hc : 0 < 4 / Real.pi := by positivity
    rw [least_denominator hx]
    change leastBase (y x) (leastIndex (y x)) / leastScale (y x) ≤
      ch07LeastTerm 4 ch07Chi4 x / ((4 / Real.pi) * leastScale (y x))
    have heq : leastBase (y x) (leastIndex (y x)) / leastScale (y x) =
        ((4 / Real.pi) * leastBase (y x) (leastIndex (y x))) /
          ((4 / Real.pi) * leastScale (y x)) := by
      field_simp [hs.ne', hc.ne'] <;> ring
    rw [heq]
    exact div_le_div_of_nonneg_right (least_term_bounds hx).1 (mul_pos hc hs).le
  · filter_upwards [hpos] with x hx
    have hs : 0 < leastScale (y x) := leastScale_pos (by dsimp [y]; positivity)
    have hc : 0 < 4 / Real.pi := by positivity
    rw [least_denominator hx]
    change ch07LeastTerm 4 ch07Chi4 x / ((4 / Real.pi) * leastScale (y x)) ≤
      leastBase (y x) (leastIndex (y x)) / leastScale (y x) *
        leastWeight (leastIndex (y x))
    have heq : leastBase (y x) (leastIndex (y x)) / leastScale (y x) *
        leastWeight (leastIndex (y x)) =
        ((4 / Real.pi) * (leastBase (y x) (leastIndex (y x)) *
          leastWeight (leastIndex (y x)))) / ((4 / Real.pi) * leastScale (y x)) := by
      field_simp [hs.ne', hc.ne'] <;> ring
    rw [heq]
    exact div_le_div_of_nonneg_right (least_term_bounds hx).2 (mul_pos hc hs).le
