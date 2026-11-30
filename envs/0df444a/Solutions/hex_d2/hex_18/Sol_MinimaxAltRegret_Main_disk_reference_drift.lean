-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_reference_drift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:30:01.243983+00:00
-- url     : https://prove2.me/submissions/12cced7d-4923-4000-a539-8d2ac29d9bf8

import Theorems.hex_08.hex_85.Thm_MinimaxAltRegret_Main_disk_epoch_structure

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.FDrift
open MinimaxAltRegret.Main

lemma inner_dir (φ ψ : ℝ) : inner ℝ (diskDir φ) (diskDir ψ) = Real.cos (ψ - φ) := by
  simp [diskDir, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]

lemma cos_diff_le {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hpi : a + B ≤ Real.pi) :
    Real.cos a - Real.cos (a + B) ≤ B * (a + B) := by
  rw [Real.cos_sub_cos]
  have e1 : (a + (a + B)) / 2 = a + B / 2 := by ring
  have e2 : (a - (a + B)) / 2 = -(B / 2) := by ring
  rw [e1, e2, Real.sin_neg]
  have s1 : 0 ≤ Real.sin (a + B / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ Real.sin (B / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have t1 : Real.sin (a + B / 2) ≤ a + B / 2 := Real.sin_le (by linarith)
  have t2 : Real.sin (B / 2) ≤ B / 2 := Real.sin_le (by linarith)
  have : Real.sin (a + B / 2) * Real.sin (B / 2) ≤ (a + B / 2) * (B / 2) :=
    mul_le_mul t1 t2 s2 (by linarith)
  nlinarith

/-- `s_l = √(3/8) (1/64)^l`, so that `s_l^2 = 3 δ_l`. -/
def sc (l : ℕ) : ℝ := Real.sqrt (3 / 8) * (1 / 64 : ℝ) ^ l

lemma sc_sq (l : ℕ) : sc l ^ 2 = 3 * diskDelta l := by
  unfold sc diskDelta diskScale
  rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm l 2, pow_mul]
  norm_num; ring

lemma sc_nonneg (l : ℕ) : 0 ≤ sc l := by unfold sc; positivity

lemma delta_pos (l : ℕ) : 0 < diskDelta l := by unfold diskDelta diskScale; positivity

lemma delta_le (l : ℕ) : diskDelta l ≤ 1 / 8 := by
  unfold diskDelta diskScale
  have : (1 / 4096 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma sqrt38_lt : Real.sqrt (3 / 8) < 1 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sc_le (l : ℕ) : sc l ≤ Real.sqrt (3 / 8) := by
  unfold sc
  have h1 : (1 / 64 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : 0 ≤ Real.sqrt (3 / 8) := Real.sqrt_nonneg _
  nlinarith [pow_nonneg (show (0:ℝ) ≤ 1/64 by norm_num) l]

lemma cos_one_le : Real.cos 1 ≤ 7 / 8 := by
  have h := Real.cos_bound (x := 1) (by norm_num)
  rw [abs_le] at h
  norm_num at h
  linarith [h.2]

lemma angle_nonneg (l : ℕ) : 0 ≤ diskAngle l := Real.arccos_nonneg _

lemma angle_le_one (l : ℕ) : diskAngle l ≤ 1 := by
  unfold diskAngle
  have h := delta_le l
  calc Real.arccos (1 - diskDelta l) ≤ Real.arccos (Real.cos 1) :=
        Real.arccos_le_arccos (by linarith [cos_one_le])
    _ = 1 := Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])

lemma cos_angle (l : ℕ) : Real.cos (diskAngle l) = 1 - diskDelta l := by
  unfold diskAngle
  have h := delta_le l
  have h' := delta_pos l
  exact Real.cos_arccos (by linarith) (by linarith)

lemma angle_le_sc (l : ℕ) : diskAngle l ≤ sc l := by
  set θ := diskAngle l with hθ
  have h0 := angle_nonneg l
  have h1 := angle_le_one l
  have hc := Real.cos_bound (x := θ) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_le, abs_of_nonneg h0] at hc
  have hcos := cos_angle l
  rw [← hθ] at hcos
  have h4 : θ ^ 4 ≤ θ ^ 2 := by
    have : θ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg θ]
  have hsq : θ ^ 2 ≤ sc l ^ 2 := by
    rw [sc_sq]; nlinarith [hc.2]
  have hs := sc_nonneg l
  nlinarith

lemma len_delta (k : ℕ) : (diskLen k : ℝ) * diskDelta k ≤ 9 / 16 := by
  have hd := delta_pos k
  have hd8 := delta_le k
  have hp : diskProb k = diskDelta k / (1 + diskDelta k) := rfl
  have hn : (diskLen k : ℝ) ≤ 1 / (2 * diskProb k) := by
    unfold diskLen
    exact Nat.floor_le (by rw [hp]; positivity)
  have : 1 / (2 * diskProb k) = (1 + diskDelta k) / (2 * diskDelta k) := by
    rw [hp]; field_simp
  rw [this] at hn
  have := mul_le_mul_of_nonneg_right hn hd.le
  rw [div_mul_eq_mul_div, mul_div_mul_comm, div_self hd.ne'] at this
  · nlinarith
  

lemma drift_le (β : ℕ → Bool) (k J : ℕ) :
    ∑ l ∈ Finset.Ico (k+1) J, (if diskHit β l then diskAngle l else 0) ≤ sc k / 63 := by
  calc ∑ l ∈ Finset.Ico (k+1) J, (if diskHit β l then diskAngle l else 0)
      ≤ ∑ l ∈ Finset.Ico (k+1) J, sc l := by
        apply Finset.sum_le_sum; intro l _
        split_ifs
        · exact angle_le_sc l
        · exact sc_nonneg l
    _ = Real.sqrt (3 / 8) * ∑ l ∈ Finset.Ico (k+1) J, (1 / 64 : ℝ) ^ l := by
        unfold sc; rw [Finset.mul_sum]
    _ ≤ Real.sqrt (3 / 8) * ((1 / 64 : ℝ) ^ (k+1) / (1 - 1 / 64)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = sc k / 63 := by unfold sc; rw [pow_succ]; ring

end MinimaxAltRegret.Main.FDrift

open MinimaxAltRegret.Main MinimaxAltRegret.Main.FDrift in
theorem solution (J : ℕ) (β : ℕ → Bool) (k : ℕ) (hk : k < J) :
    diskEpochCost J β k (diskDir (diskPhase β J)) ≤
      diskEpochCost J β k (diskDir (diskPhase β (k+1))) + 3 / 80 := by
  obtain ⟨_, hE, _⟩ := disk_epoch_structure
  set φ := diskPhase β k with hφ
  set a : ℝ := (if diskHit β k then diskAngle k else 0) with ha_def
  set B : ℝ := ∑ l ∈ Finset.Ico (k+1) J, (if diskHit β l then diskAngle l else 0) with hB_def
  have hph1 : diskPhase β (k+1) = φ + a := by
    simp only [hφ, ha_def, diskPhase, Finset.sum_range_succ]
  have hphJ : diskPhase β J = φ + a + B := by
    rw [← hph1, hB_def]; unfold diskPhase
    exact (Finset.sum_range_add_sum_Ico _ (show k+1 ≤ J by omega)).symm
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun l _ => by
    split_ifs
    · exact angle_nonneg l
    · exact le_refl 0)
  have hBle : B ≤ sc k / 63 := drift_le β k J
  have ha0 : 0 ≤ a := by rw [ha_def]; split_ifs; exact angle_nonneg k; exact le_refl 0
  have hale : a ≤ sc k := by
    rw [ha_def]; split_ifs; exact angle_le_sc k; exact sc_nonneg k
  have hs1 : sc k < 1 := lt_of_le_of_lt (sc_le k) sqrt38_lt
  have hpi : a + B ≤ Real.pi := by
    have := sc_nonneg k; linarith [Real.pi_gt_three]
  have hcos_mono : Real.cos (a + B) ≤ Real.cos a :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha0 hpi (by linarith)
  set D := Real.cos a - Real.cos (a + B) with hD
  have hround : ∀ i ∈ Finset.range (diskLen k),
      diskLoss J β (diskStart k + i) (diskDir (φ + a + B)) -
        diskLoss J β (diskStart k + i) (diskDir (φ + a)) ≤ D / 2 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : diskEpochOf (diskStart k + i) = k := hE k i hi'.le
    unfold diskLoss
    rw [he, if_pos ⟨hk, by omega⟩]
    cases hb : β (diskStart k + i)
    · simp only [Bool.false_eq_true, if_false, diskH1, inner_dir]
      have e1 : φ + a + B - φ = a + B := by ring
      have e2 : φ + a - φ = a := by ring
      rw [e1, e2, hD]; linarith
    · simp only [if_true, diskH2, inner_dir]
      have hhit : diskHit β k := ⟨i, hi, hb⟩
      have haα : a = diskAngle k := by rw [ha_def, if_pos hhit]
      have hca : Real.cos a = 1 - diskDelta k := by rw [haα]; exact cos_angle k
      have e1 : φ + a + B - φ = a + B := by ring
      have e2 : φ + a - φ = a := by ring
      rw [e1, e2]
      have hd := delta_pos k
      have hneg : 1 - (1 - Real.cos (a + B)) / diskDelta k ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hd]; linarith
      rw [max_eq_right hneg]
      have : 0 ≤ max (1 - (1 - Real.cos a) / diskDelta k) 0 := le_max_right _ _
      have hD0 : 0 ≤ D := by rw [hD]; linarith
      nlinarith
  have hsum := Finset.sum_le_sum hround
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold diskEpochCost
  rw [hphJ, hph1]
  have hDle : D ≤ B * (a + B) := cos_diff_le ha0 hB0 hpi
  have hn0 : (0 : ℝ) ≤ diskLen k := Nat.cast_nonneg _
  have hnd := len_delta k
  have hsq := sc_sq k
  have hs0 := sc_nonneg k
  have hBa : B * (a + B) ≤ (sc k / 63) * (sc k + sc k / 63) :=
    mul_le_mul hBle (by linarith) (by linarith) (by positivity)
  have key : (diskLen k : ℝ) * D ≤ 108 / 3969 := by
    calc (diskLen k : ℝ) * D ≤ (diskLen k : ℝ) * ((sc k / 63) * (sc k + sc k / 63)) :=
          mul_le_mul_of_nonneg_left (hDle.trans hBa) hn0
      _ = 192 / 3969 * ((diskLen k : ℝ) * diskDelta k) := by
          have : (sc k / 63) * (sc k + sc k / 63) = 64 / 3969 * sc k ^ 2 := by ring
          rw [this, hsq]; ring
      _ ≤ 192 / 3969 * (9 / 16) := by gcongr
      _ = 108 / 3969 := by norm_num
  nlinarith
