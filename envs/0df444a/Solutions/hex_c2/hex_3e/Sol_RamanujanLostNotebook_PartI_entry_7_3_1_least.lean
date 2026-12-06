-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_7_3_1_least
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:55:49.674763+00:00
-- url     : https://prove2.me/submissions/48de0724-4a6b-4242-bbff-53e92b3c221c

import Definitions.hex_f8.hex_31.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi3
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_b9.hex_28.Def_RamanujanLostNotebook_PartI_ch07_ch07LeastTerm
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_53.hex_3c.Def_RNotes_PartI_Chapter07_Entry_7_3_1
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_3_1_least`

Title: Least even-indexed term.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.3.1, p. 189, eq. (7.3.9).
Follows from: nothing in rnote. `RNotes.PartI.Chapter07.Entry_7_3_1.part02TranscriptionStatus` is a String recording that (7.3.9) is not yet transcribed (the source treats the index ν continuously); there is no Prop and no theorem for the least-term claim.
Difference: rnote does not prove this node; it must be proved directly from `ch07Coefficient 3 ch07Chi3`, whose only rnote input is the analogue `RNotes.PartI.Chapter07.Entry_7_3_1.coefficient` (same formula, different zeta and L series, see `entry_7_3_1_a2`).
Difference: the platform reads the least term as the infimum `ch07LeastTerm` over even indices 2n+2 only, asserts positivity and attainment for every x > 0, and states the asymptotic as a ratio tending to 1 as x tends to 0 from the right; none of these choices is in rnote.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

open scoped BigOperators Topology

/-! All estimates below concern the actual grouped platform series. -/

private noncomputable def e731g (s m : ℕ) : ℝ :=
  1 / ((m + 1 : ℕ) : ℝ) ^ s

private theorem e731g_sum (s : ℕ) (hs : 1 < s) : Summable (e731g s) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) :=
    Real.summable_one_div_nat_pow.mpr hs
  exact (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ s) 1).2 h

private theorem e731zeta_ge (s : ℕ) (hs : 1 < s) : 1 ≤ ch07Zeta s := by
  change 1 ≤ ∑' m, e731g s m
  have h := (e731g_sum s hs).sum_le_tsum ({0} : Finset ℕ)
    (fun m _ => by unfold e731g; positivity)
  simpa [e731g] using h

private theorem e731zeta_limit :
    Tendsto (fun s : ℕ => ch07Zeta (s + 2)) atTop (𝓝 1) := by
  let C : ℝ := ∑' m : ℕ, e731g 2 (m + 1)
  have hC : Summable (fun m : ℕ => e731g 2 (m + 1)) :=
    (summable_nat_add_iff 1).2 (e731g_sum 2 (by decide))
  have hbound (s : ℕ) : ch07Zeta (s + 2) ≤ 1 + (1 / 2 : ℝ) ^ s * C := by
    have htail : Summable (fun m : ℕ => e731g (s + 2) (m + 1)) :=
      (summable_nat_add_iff 1).2 (e731g_sum (s + 2) (by omega))
    have hp (m : ℕ) :
        e731g (s + 2) (m + 1) ≤ (1 / 2 : ℝ) ^ s * e731g 2 (m + 1) := by
      let b : ℝ := ((m + 1 + 1 : ℕ) : ℝ)
      have hb : 2 ≤ b := by
        dsimp [b]
        exact_mod_cast (show 2 ≤ m + 1 + 1 by omega)
      have hb0 : 0 < b := by linarith
      have hi : 1 / b ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hb
      change 1 / b ^ (s + 2) ≤ (1 / 2 : ℝ) ^ s * (1 / b ^ 2)
      calc
        _ = (1 / b) ^ s * (1 / b ^ 2) := by
          rw [div_pow, one_pow, pow_add]
          field_simp [hb0.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hi s) (by positivity)
    have hh := htail.tsum_le_tsum hp (hC.mul_left ((1 / 2 : ℝ) ^ s))
    rw [tsum_mul_left] at hh
    change ch07Zeta (s + 2) ≤ 1 + (1 / 2 : ℝ) ^ s * C
    change (∑' m, e731g (s + 2) m) ≤ _
    rw [(e731g_sum (s + 2) (by omega)).tsum_eq_zero_add]
    have h0 : e731g (s + 2) 0 = 1 := by simp [e731g]
    rw [h0]
    exact add_le_add_right hh 1
  have ht : Tendsto (fun s : ℕ => (1 / 2 : ℝ) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto (fun s : ℕ => 1 + (1 / 2 : ℝ) ^ s * C) atTop (𝓝 1) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds.add (ht.mul_const C) :
        Tendsto (fun s : ℕ => 1 + (1 / 2 : ℝ) ^ s * C) atTop (𝓝 (1 + 0 * C)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun s => e731zeta_ge (s + 2) (by omega))
    (Eventually.of_forall hbound)

private theorem e731block (s m : ℕ) :
    ch07LTerm 3 ch07Chi3 s m =
      1 / ((3 * m + 1 : ℕ) : ℝ) ^ s -
        1 / ((3 * m + 2 : ℕ) : ℝ) ^ s := by
  have h1 : 3 * m + 1 ≠ 0 := by omega
  have h2 : 3 * m + 2 ≠ 0 := by omega
  norm_num [ch07LTerm, Finset.sum_range_succ, ch07Chi3, h1, h2] <;> ring

private theorem e731block_bounds (s m : ℕ) :
    0 ≤ ch07LTerm 3 ch07Chi3 s m ∧
      ch07LTerm 3 ch07Chi3 s m ≤ e731g s m := by
  have hpos : 0 < ((3 * m + 1 : ℕ) : ℝ) := by positivity
  have hp : ((3 * m + 1 : ℕ) : ℝ) ≤ ((3 * m + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 3 * m + 1 ≤ 3 * m + 2 by omega)
  have hle : ((m + 1 : ℕ) : ℝ) ≤ ((3 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m + 1 ≤ 3 * m + 1 by omega)
  rw [e731block, e731g]
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le
      (pow_pos hpos s) (pow_le_pow_left₀ hpos.le hp s))
  · calc
      _ ≤ 1 / ((3 * m + 1 : ℕ) : ℝ) ^ s := sub_le_self _ (by positivity)
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) hle s)

private theorem e731L_bounds (s : ℕ) (hs : 1 < s) :
    1 - (1 / 2 : ℝ) ^ s ≤ ch07L 3 ch07Chi3 s ∧
      ch07L 3 ch07Chi3 s ≤ ch07Zeta s := by
  have hg := e731g_sum s hs
  have hl : Summable (ch07LTerm 3 ch07Chi3 s) :=
    Summable.of_nonneg_of_le (fun m => (e731block_bounds s m).1)
      (fun m => (e731block_bounds s m).2) hg
  constructor
  · have hh := hl.sum_le_tsum ({0} : Finset ℕ)
      (fun m _ => (e731block_bounds s m).1)
    change _ ≤ ∑' m, ch07LTerm 3 ch07Chi3 s m
    simpa [e731block, div_pow] using hh
  · exact hl.tsum_le_tsum (fun m => (e731block_bounds s m).2) hg

private theorem e731L_limit :
    Tendsto (fun s : ℕ => ch07L 3 ch07Chi3 (s + 2)) atTop (𝓝 1) := by
  have hp : Tendsto (fun s : ℕ => (1 / 2 : ℝ) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto (fun s : ℕ => 1 - (1 / 2 : ℝ) ^ (s + 2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub (hp.comp (tendsto_add_atTop_nat 2)) :
        Tendsto (fun s : ℕ => 1 - (1 / 2 : ℝ) ^ (s + 2)) atTop (𝓝 (1 - 0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl e731zeta_limit
    (Eventually.of_forall fun s => (e731L_bounds (s + 2) (by omega)).1)
    (Eventually.of_forall fun s => (e731L_bounds (s + 2) (by omega)).2)

private def e731K (n : ℕ) : ℕ := 2 * n + 2

private noncomputable def e731w (n : ℕ) : ℝ :=
  ch07Zeta (e731K n) * ch07L 3 ch07Chi3 (e731K n + 1)

private theorem e731w_lower (n : ℕ) : (1 / 2 : ℝ) ≤ e731w n := by
  have hz := e731zeta_ge (e731K n) (by unfold e731K; omega)
  have hL := (e731L_bounds (e731K n + 1) (by unfold e731K; omega)).1
  have hp : (1 / 2 : ℝ) ^ (e731K n + 1) ≤ 1 / 2 := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _
  have hl : (1 / 2 : ℝ) ≤ ch07L 3 ch07Chi3 (e731K n + 1) := by linarith
  unfold e731w
  calc
    _ = 1 * (1 / 2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul hz hl (by norm_num) (by linarith)

private theorem e731w_limit : Tendsto e731w atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  have h1 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  change Tendsto (fun n : ℕ =>
    ch07Zeta (2 * n + 2) * ch07L 3 ch07Chi3 (2 * n + 2 + 1)) atTop (𝓝 1)
  simpa only [Function.comp_def, one_mul,
    show ∀ n : ℕ, 2 * n + 1 + 2 = 2 * n + 2 + 1 by intro n; omega] using
      (e731zeta_limit.comp h0).mul (e731L_limit.comp h1)

/-! The minimum of the factorial model, and the minimum with positive weights. -/

private noncomputable def e731base (t : ℝ) (n : ℕ) : ℝ :=
  ((2 * n + 1).factorial : ℝ) / t ^ e731K n

private theorem e731base_pos (t : ℝ) (ht : 0 < t) (n : ℕ) :
    0 < e731base t n := by
  unfold e731base
  exact div_pos (by exact_mod_cast Nat.factorial_pos (2 * n + 1)) (pow_pos ht _)

private theorem e731base_succ (t : ℝ) (ht : 0 < t) (n : ℕ) :
    e731base t (n + 1) =
      e731base t n * ((e731K n : ℝ) * ((e731K n : ℝ) + 1) / t ^ 2) := by
  unfold e731base e731K
  rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ,
    show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add]
  push_cast
  field_simp [ht.ne'] <;> ring

private theorem e731base_growth (t : ℝ) (ht : 0 < t) :
    Tendsto (e731base t) atTop atTop := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * t ^ 2)
  have hr (m : ℕ) : (2 : ℝ) ≤
      (e731K (m + N) : ℝ) * ((e731K (m + N) : ℝ) + 1) / t ^ 2 := by
    have hk : (N : ℝ) ≤ (e731K (m + N) : ℝ) := by
      exact_mod_cast (show N ≤ e731K (m + N) by unfold e731K; omega)
    have hk0 : 0 ≤ (e731K (m + N) : ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ (e731K (m + N) : ℝ) + 1 by linarith) hk0
    apply (le_div_iff₀ (pow_pos ht 2)).2
    nlinarith only [hh, hk, hN]
  have hbound (m : ℕ) : e731base t N * (2 : ℝ) ^ m ≤ e731base t (m + N) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, show m + 1 + N = m + N + 1 by omega, e731base_succ t ht]
      rw [← mul_assoc]
      exact mul_le_mul ih (hr m) (by norm_num) (e731base_pos t ht (m + N)).le
  apply (tendsto_add_atTop_iff_nat N).1
  apply tendsto_atTop.2
  intro b
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [tendsto_atTop.1 hpow (b / e731base t N)] with m hm
  have hh := (div_le_iff₀ (e731base_pos t ht N)).1 hm
  calc
    b ≤ (2 : ℝ) ^ m * e731base t N := hh
    _ = e731base t N * (2 : ℝ) ^ m := mul_comm _ _
    _ ≤ _ := hbound m

private noncomputable def e731weighted (w : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  w n * e731base t n

private theorem e731min_exists (w : ℕ → ℝ) (hw : ∀ n, (1 / 2 : ℝ) ≤ w n)
    (t : ℝ) (ht : 0 < t) :
    ∃ n : ℕ, ∀ m : ℕ, e731weighted w t n ≤ e731weighted w t m := by
  have hg : Tendsto (e731weighted w t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 (e731base_growth t ht) (2 * b)] with m hm
    have h := mul_le_mul_of_nonneg_right (hw m) (e731base_pos t ht m).le
    unfold e731weighted
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hg (e731weighted w t 0))
  obtain ⟨i, hi⟩ := Finite.exists_min (fun j : Fin (N + 1) => e731weighted w t j)
  refine ⟨i.val, fun m => ?_⟩
  by_cases hm : m < N + 1
  · exact hi ⟨m, hm⟩
  · exact (hi ⟨0, by omega⟩).trans (hN m (by omega))

private noncomputable def e731index (w : ℕ → ℝ) (hw : ∀ n, (1 / 2 : ℝ) ≤ w n)
    (t : ℝ) : ℕ :=
  if ht : 0 < t then Classical.choose (e731min_exists w hw t ht) else 0

private theorem e731index_spec (w : ℕ → ℝ) (hw : ∀ n, (1 / 2 : ℝ) ≤ w n)
    (t : ℝ) (ht : 0 < t) (m : ℕ) :
    e731weighted w t (e731index w hw t) ≤ e731weighted w t m := by
  rw [e731index, dif_pos ht]
  exact Classical.choose_spec (e731min_exists w hw t ht) m

private theorem e731index_limit (w : ℕ → ℝ) (hw : ∀ n, (1 / 2 : ℝ) ≤ w n) :
    Tendsto (e731index w hw) atTop atTop := by
  have hp (n : ℕ) : 0 < w n := lt_of_lt_of_le (by norm_num) (hw n)
  have hstep (n : ℕ) : ∀ᶠ t : ℝ in atTop,
      e731weighted w t (n + 1) < e731weighted w t n := by
    let C : ℝ := w (n + 1) * ((e731K n : ℝ) * ((e731K n : ℝ) + 1))
    filter_upwards [eventually_gt_atTop (max 1 (C / w n))] with t ht
    have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
    have ht0 : 0 < t := by linarith
    have hc : C < t * w n :=
      (div_lt_iff₀ (hp n)).1 ((le_max_right _ _).trans_lt ht)
    have hsq : t ≤ t ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ t - 1 by linarith) ht0.le]
    have hct : C < w n * t ^ 2 := by
      calc
        C < t * w n := hc
        _ = w n * t := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (hp n).le
    calc
      e731weighted w t (n + 1) = e731base t n * (C / t ^ 2) := by
        unfold e731weighted C
        rw [e731base_succ t ht0]
        ring
      _ < e731base t n * w n := mul_lt_mul_of_pos_left
        ((div_lt_iff₀ (pow_pos ht0 2)).2 hct) (e731base_pos t ht0 n)
      _ = e731weighted w t n := by unfold e731weighted; ring
  apply tendsto_atTop.2
  intro N
  induction N with
  | zero => exact Eventually.of_forall fun t => Nat.zero_le _
  | succ N ih =>
    filter_upwards [ih, hstep N, eventually_gt_atTop (0 : ℝ)] with t hn hs ht
    by_contra! hbad
    have he : e731index w hw t = N := by omega
    have hm := e731index_spec w hw t ht (N + 1)
    rw [he] at hm
    exact (not_lt_of_ge hm) hs

private theorem e731one_lower (n : ℕ) : (1 / 2 : ℝ) ≤ (fun _ : ℕ => (1 : ℝ)) n := by
  norm_num

private noncomputable def e731bi (t : ℝ) : ℕ :=
  e731index (fun _ => 1) e731one_lower t

private noncomputable def e731ai (t : ℝ) : ℕ :=
  e731index e731w e731w_lower t

private theorem e731bi_spec (t : ℝ) (ht : 0 < t) (m : ℕ) :
    e731base t (e731bi t) ≤ e731base t m := by
  simpa only [e731bi, e731weighted, one_mul] using
    e731index_spec (fun _ => 1) e731one_lower t ht m

private theorem e731bi_close (t : ℝ) (ht : 0 < t) :
    |(e731K (e731bi t) : ℝ) - t| ≤ 2 := by
  let n := e731bi t
  let k : ℝ := e731K n
  have hk : 0 < k := by dsimp [k, e731K]; positivity
  have hmin := e731bi_spec t ht (n + 1)
  change e731base t n ≤ e731base t (n + 1) at hmin
  rw [e731base_succ t ht] at hmin
  have hrat : 1 ≤ k * (k + 1) / t ^ 2 := by
    apply le_of_mul_le_mul_left ?_ (e731base_pos t ht n)
    simpa only [mul_one, k] using hmin
  have hlow : t ^ 2 ≤ k * (k + 1) := by
    simpa only [one_mul] using (le_div_iff₀ (pow_pos ht 2)).1 hrat
  have hleft : t ≤ k + 1 := by
    by_contra! hh
    have hh' := mul_pos (sub_pos.mpr hh) (show 0 < t + (k + 1) by positivity)
    nlinarith [hh', hk]
  have hright : k ≤ t + 2 := by
    by_cases hz : e731bi t = 0
    · have hk0 : k = 2 := by
        change (e731K (e731bi t) : ℝ) = 2
        rw [hz]
        norm_num [e731K]
      rw [hk0]
      linarith
    · obtain ⟨m, hnm⟩ : ∃ m : ℕ, e731bi t = m + 1 :=
        ⟨e731bi t - 1, by omega⟩
      have hm := e731bi_spec t ht m
      rw [hnm, e731base_succ t ht] at hm
      have hrat' : (e731K m : ℝ) * ((e731K m : ℝ) + 1) / t ^ 2 ≤ 1 := by
        apply le_of_mul_le_mul_left ?_ (e731base_pos t ht m)
        simpa only [mul_one] using hm
      have hh := (div_le_iff₀ (pow_pos ht 2)).1 hrat'
      have hk' : k = (e731K m : ℝ) + 2 := by
        change (e731K (e731bi t) : ℝ) = (e731K m : ℝ) + 2
        rw [hnm]
        unfold e731K
        push_cast <;> ring
      by_contra! h
      have hh' := mul_pos (show 0 < (e731K m : ℝ) - t by linarith)
        (show 0 < (e731K m : ℝ) + t by positivity)
      have hkm : 0 ≤ (e731K m : ℝ) := by positivity
      nlinarith [hh', hkm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! Stirling at the actual even-indexed factorial minimum. -/

private noncomputable def e731model (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt t * Real.exp (-t)

private theorem e731model_pos (t : ℝ) (ht : 0 < t) : 0 < e731model t := by
  unfold e731model
  positivity

private theorem e731saddle_bounds (t k : ℝ) (ht : 0 < t) (hk : 0 < k) :
    0 ≤ k * Real.log (k / t) - k + t ∧
      k * Real.log (k / t) - k + t ≤ (k - t) ^ 2 / t := by
  have h1 := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos hk ht)) hk.le
  rw [inv_div] at h1
  have he : k * (1 - t / k) = k - t := by field_simp [hk.ne'] <;> ring
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hk ht)) hk.le
  have he' : k * (k / t - 1) - k + t = (k - t) ^ 2 / t := by
    field_simp [ht.ne'] <;> ring
  constructor
  · linarith
  · rw [← he']
    linarith

private theorem e731stirling_eq (t : ℝ) (ht : 0 < t) (n : ℕ) :
    e731base t n / e731model t =
      (Stirling.stirlingSeq (e731K n) / Real.sqrt Real.pi) *
        Real.sqrt (t / (e731K n : ℝ)) *
        Real.exp ((e731K n : ℝ) * Real.log ((e731K n : ℝ) / t) -
          (e731K n : ℝ) + t) := by
  let k := e731K n
  have hk : (0 : ℝ) < (k : ℝ) := by dsimp [k, e731K]; positivity
  have hkN : k = (2 * n + 1) + 1 := by dsimp [k, e731K] <;> omega
  have hfac : ((2 * n + 1).factorial : ℝ) = (k.factorial : ℝ) / (k : ℝ) := by
    have hf : (k.factorial : ℝ) =
        (k : ℝ) * ((2 * n + 1).factorial : ℝ) := by
      rw [hkN] <;> exact_mod_cast (Nat.factorial_succ (2 * n + 1))
    apply (eq_div_iff hk.ne').2
    rw [hf] <;> ring
  have hpow : (((k : ℝ) / Real.exp 1) ^ k) / t ^ k =
      Real.exp ((k : ℝ) * Real.log ((k : ℝ) / t) - (k : ℝ)) := by
    rw [← div_pow]
    have he : Real.exp (Real.log ((k : ℝ) / t) - 1) =
        ((k : ℝ) / Real.exp 1) / t := by
      rw [Real.exp_sub, Real.exp_log (div_pos hk ht)]
      ring
    rw [← he, ← Real.exp_nat_mul]
    congr 1
    ring
  have hsqrt : Real.sqrt (2 * (k : ℝ)) / (k : ℝ) =
      Real.sqrt 2 / Real.sqrt (k : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
      Real.mul_self_sqrt hk.le
    calc
      Real.sqrt 2 * Real.sqrt (k : ℝ) / (k : ℝ) =
          Real.sqrt 2 * Real.sqrt (k : ℝ) /
            (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by rw [hs]
      _ = _ := by field_simp [(Real.sqrt_pos.2 hk).ne'] <;> ring
  have hb : e731base t n = Stirling.stirlingSeq k *
      (Real.sqrt 2 / Real.sqrt (k : ℝ)) *
      Real.exp ((k : ℝ) * Real.log ((k : ℝ) / t) - (k : ℝ)) := by
    change ((2 * n + 1).factorial : ℝ) / t ^ k = _
    rw [hfac, ← hsqrt, ← hpow, Stirling.stirlingSeq]
    field_simp [ht.ne', hk.ne', (Real.sqrt_pos.2 (show 0 < 2 * (k : ℝ) by positivity)).ne',
      (Real.exp_pos 1).ne'] <;> ring
  change e731base t n / e731model t =
    (Stirling.stirlingSeq k / Real.sqrt Real.pi) * Real.sqrt (t / (k : ℝ)) *
      Real.exp ((k : ℝ) * Real.log ((k : ℝ) / t) - (k : ℝ) + t)
  rw [hb, e731model, Real.sqrt_div ht.le, Real.exp_add, Real.exp_neg]
  field_simp [ht.ne', hk.ne', (Real.sqrt_pos.2 ht).ne', (Real.sqrt_pos.2 hk).ne',
    (Real.sqrt_pos.2 Real.pi_pos).ne',
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.exp_pos t).ne'] <;> ring

private theorem e731base_limit :
    Tendsto (fun t : ℝ => e731base t (e731bi t) / e731model t) atTop (𝓝 1) := by
  let k : ℝ → ℕ := fun t => e731K (e731bi t)
  have hi : Tendsto e731bi atTop atTop := e731index_limit (fun _ => 1) e731one_lower
  have hkTop : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [tendsto_atTop.1 hi N] with t ht
    dsimp [k, e731K]
    omega
  have hInv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (2 : ℝ)
  have h4 : Tendsto (fun t : ℝ => 4 / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (4 : ℝ)
  have hlow : Tendsto (fun t : ℝ => 1 - 2 / t) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub h2 :
        Tendsto (fun t : ℝ => 1 - 2 / t) atTop (𝓝 (1 - 0)))
  have hhigh : Tendsto (fun t : ℝ => 1 + 2 / t) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add h2 :
        Tendsto (fun t : ℝ => 1 + 2 / t) atTop (𝓝 (1 + 0)))
  have hkrel : Tendsto (fun t : ℝ => (k t : ℝ) / t) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hc := (abs_le.mp (e731bi_close t ht)).1
      change -(2 : ℝ) ≤ (k t : ℝ) - t at hc
      apply (le_div_iff₀ ht).2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ ht.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hc := (abs_le.mp (e731bi_close t ht)).2
      change (k t : ℝ) - t ≤ 2 at hc
      apply (div_le_iff₀ ht).2
      rw [add_mul, one_mul, div_mul_cancel₀ _ ht.ne']
      linarith
  have hroot : Tendsto (fun t : ℝ => Real.sqrt (t / (k t : ℝ))) atTop (𝓝 1) := by
    have hh : Tendsto (fun t : ℝ => t / (k t : ℝ)) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using hkrel.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hh
  let E : ℝ → ℝ := fun t => (k t : ℝ) * Real.log ((k t : ℝ) / t) - (k t : ℝ) + t
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (e731saddle_bounds t (k t) ht (by dsimp [k, e731K]; positivity)).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hc := abs_le.mp (e731bi_close t ht)
      have hc1 : -(2 : ℝ) ≤ (k t : ℝ) - t := hc.1
      have hc2 : (k t : ℝ) - t ≤ 2 := hc.2
      have hsq : ((k t : ℝ) - t) ^ 2 ≤ 4 := by
        nlinarith [mul_nonneg (show 0 ≤ 2 - ((k t : ℝ) - t) by linarith)
          (show 0 ≤ 2 + ((k t : ℝ) - t) by linarith)]
      exact ((e731saddle_bounds t (k t) ht (by dsimp [k, e731K]; positivity)).2).trans
        (div_le_div_of_nonneg_right hsq ht.le)
  have hexp : Tendsto (fun t : ℝ => Real.exp (E t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hE
  have hs : Tendsto (fun t : ℝ => Stirling.stirlingSeq (k t) / Real.sqrt Real.pi)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, div_self (Real.sqrt_pos.2 Real.pi_pos).ne'] using
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkTop).div_const (Real.sqrt Real.pi)
  have hh := (hs.mul hroot).mul hexp
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (e731stirling_eq t ht (e731bi t)).symm

private theorem e731weighted_limit :
    Tendsto (fun t : ℝ => e731weighted e731w t (e731ai t) / e731model t)
      atTop (𝓝 1) := by
  have ha : Tendsto e731ai atTop atTop := e731index_limit e731w e731w_lower
  have hb : Tendsto e731bi atTop atTop := e731index_limit (fun _ => 1) e731one_lower
  have hl := (e731w_limit.comp ha).mul e731base_limit
  have hu := (e731w_limit.comp hb).mul e731base_limit
  simp only [Function.comp_apply, one_mul] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := mul_le_mul_of_nonneg_left (e731bi_spec t ht (e731ai t))
      (show 0 ≤ e731w (e731ai t) by linarith [e731w_lower (e731ai t)])
    simpa only [e731weighted, mul_div_assoc] using
      div_le_div_of_nonneg_right h (e731model_pos t ht).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := e731index_spec e731w e731w_lower t ht (e731bi t)
    simpa only [e731ai, e731weighted, mul_div_assoc] using
      div_le_div_of_nonneg_right h (e731model_pos t ht).le

/-! Transfer the scaled model back to the statement's x variable. -/

private noncomputable def e731B : ℝ := 2 * Real.pi / Real.sqrt 3
private noncomputable def e731T (x : ℝ) : ℝ := e731B ^ 2 / x
private noncomputable def e731A : ℝ := 4 / e731B

private theorem e731B_pos : 0 < e731B := by unfold e731B; positivity
private theorem e731A_pos : 0 < e731A := div_pos (by norm_num) e731B_pos

private theorem e731T_pos (x : ℝ) (hx : 0 < x) : 0 < e731T x := by
  unfold e731T
  exact div_pos (pow_pos e731B_pos 2) hx

private theorem e731term_eq (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ch07Coefficient 3 ch07Chi3 (2 * n + 2) * x ^ (2 * n + 2) =
      e731A * e731weighted e731w (e731T x) n := by
  have hG : Real.Gamma (e731K n : ℝ) = ((2 * n + 1).factorial : ℝ) := by
    rw [show e731K n = (2 * n + 1) + 1 by unfold e731K; omega, Nat.cast_add, Nat.cast_one]
    exact Real.Gamma_nat_eq_factorial (2 * n + 1)
  change ch07Coefficient 3 ch07Chi3 (e731K n) * x ^ e731K n = _
  unfold ch07Coefficient e731A e731weighted e731w e731base e731T
  change 4 * Real.Gamma (e731K n : ℝ) * ch07Zeta (e731K n) *
      ch07L 3 ch07Chi3 (e731K n + 1) / e731B ^ (2 * e731K n + 1) *
        x ^ e731K n = _
  rw [hG, pow_succ, pow_mul, div_pow]
  field_simp [e731B_pos.ne', hx.ne'] <;> ring

private theorem e731least_eq (x : ℝ) (hx : 0 < x) :
    ch07LeastTerm 3 ch07Chi3 x = e731A *
      e731weighted e731w (e731T x) (e731ai (e731T x)) := by
  let f : ℕ → ℝ := fun n =>
    ch07Coefficient 3 ch07Chi3 (2 * n + 2) * x ^ (2 * n + 2)
  let n := e731ai (e731T x)
  have hmin (m : ℕ) : f n ≤ f m := by
    dsimp only [f]
    rw [e731term_eq x hx, e731term_eq x hx]
    exact mul_le_mul_of_nonneg_left
      (e731index_spec e731w e731w_lower (e731T x) (e731T_pos x hx) m) e731A_pos.le
  have hbb : BddBelow (Set.range f) := ⟨f n, by
    rintro _ ⟨m, rfl⟩
    exact hmin m⟩
  change sInf (Set.range f) = _
  have he : sInf (Set.range f) = f n := by
    apply le_antisymm (csInf_le hbb ⟨n, rfl⟩)
    apply le_csInf (Set.range_nonempty f)
    rintro _ ⟨m, rfl⟩
    exact hmin m
  rw [he]
  exact e731term_eq x hx n

private theorem e731model_eq (x : ℝ) (hx : 0 < x) :
    e731A * e731model (e731T x) =
      (3 : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) *
        Real.exp (-4 * Real.pi ^ 2 / ((3 : ℝ) * x)) := by
  have hB2 : e731B ^ 2 = 4 * Real.pi ^ 2 / 3 := by
    unfold e731B
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hT : e731T x = 4 * Real.pi ^ 2 / (3 * x) := by
    unfold e731T
    rw [hB2]
    ring
  have hroot : Real.sqrt (e731T x) = e731B / Real.sqrt x := by
    unfold e731T
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq e731B_pos.le]
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hpiS : Real.sqrt Real.pi / Real.pi = 1 / Real.sqrt Real.pi := by
    field_simp [hpi0, hsp]
    first | exact Real.mul_self_sqrt Real.pi_pos.le | nlinarith [Real.sq_sqrt Real.pi_pos.le]
  have hscale : e731A * (Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt (e731T x)) =
      (3 : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) := by
    rw [hroot, e731A]
    calc
      _ = 4 * (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt x) / e731B ^ 2 := by
        field_simp [e731B_pos.ne', hsx] <;> ring
      _ = (3 / Real.pi) * (Real.sqrt 2 * Real.sqrt x * (Real.sqrt Real.pi / Real.pi)) := by
        rw [hB2]
        field_simp [hpi0] <;> ring
      _ = _ := by
        rw [hpiS, Real.sqrt_div (by positivity : 0 ≤ 2 * x),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
  unfold e731model
  rw [← mul_assoc, hscale, hT]
  congr 1
  congr 1
  ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
theorem solution :
    (∀ x : ℝ, 0 < x → 0 < ch07LeastTerm 3 ch07Chi3 x ∧
      ∃ n : ℕ, ch07LeastTerm 3 ch07Chi3 x =
        ch07Coefficient 3 ch07Chi3 (2 * n + 2) * x ^ (2 * n + 2)) ∧
    Filter.Tendsto
      (fun x : ℝ => ch07LeastTerm 3 ch07Chi3 x /
        ((3 : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) *
          Real.exp (-4 * Real.pi ^ 2 / ((3 : ℝ) * x))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  constructor
  · intro x hx
    have ht := e731T_pos x hx
    let n := e731ai (e731T x)
    have hpos : 0 < e731w n := lt_of_lt_of_le (by norm_num) (e731w_lower n)
    refine ⟨?_, n, ?_⟩
    · rw [e731least_eq x hx]
      exact mul_pos e731A_pos (mul_pos hpos (e731base_pos _ ht n))
    · rw [e731least_eq x hx, e731term_eq x hx]
  · have hT : Tendsto e731T (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop := by
      apply tendsto_atTop.2
      intro M
      have hi : Tendsto (fun x : ℝ => x⁻¹)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
      filter_upwards [tendsto_atTop.1 hi (M / e731B ^ 2)] with x hx
      have hh := (div_le_iff₀ (pow_pos e731B_pos 2)).1 hx
      unfold e731T
      rw [div_eq_mul_inv]
      simpa only [mul_comm] using hh
    have h := e731weighted_limit.comp hT
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    change e731weighted e731w (e731T x) (e731ai (e731T x)) /
        e731model (e731T x) = _
    rw [e731least_eq x hx0, ← e731model_eq x hx0]
    field_simp [e731A_pos.ne', (e731model_pos _ (e731T_pos x hx0)).ne'] <;> ring
