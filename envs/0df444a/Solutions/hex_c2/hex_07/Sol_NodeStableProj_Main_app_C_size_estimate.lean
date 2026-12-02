-- Prove2me | solution 1 for NodeStableProj.Main.app_C_size_estimate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:16:34.737429+00:00
-- url     : https://prove2.me/submissions/633320ed-4c93-4e0c-9b10-0a69b72cf447

import Mathlib
import Definitions.hex_7e.hex_ee.Def_PFRelease_Indist
import Definitions.hex_28.hex_ed.Def_NodeStableProj_Main_SizeEstimate

open MeasureTheory

namespace NodeStableProj.Dev.SizeEst
open NodeStableProj.Main
open Classical

noncomputable def nrm (εs : ℝ) (B : ℕ) : ℝ := ∑ w ∈ Finset.Icc (-(B : ℤ)) B, Real.exp (-εs * |(w : ℝ)|)

noncomputable def wt (εs : ℝ) (B : ℕ) (z : ℤ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-εs * |(z : ℝ)|) / nrm εs B)

lemma nrm_ge_one (εs : ℝ) (B : ℕ) : 1 ≤ nrm εs B := by
  unfold nrm
  have h0 : (0:ℤ) ∈ Finset.Icc (-(B : ℤ)) B := by simp
  calc (1:ℝ) = Real.exp (-εs * |((0:ℤ) : ℝ)|) := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun w : ℤ => Real.exp (-εs * |(w : ℝ)|))
        (fun i _ => (Real.exp_pos _).le) h0

lemma lawApply (εs δs : ℝ) (s : ℕ) (O : Set ℤ) :
    sizeEstimateLaw εs δs s O =
      ∑' z : ℤ, (if z ∈ Finset.Icc (-(sizeB εs δs : ℤ)) (sizeB εs δs) then wt εs (sizeB εs δs) z else 0)
        * (if ((s : ℤ) + sizeB εs δs + z) ∈ O then 1 else 0) := by
  unfold sizeEstimateLaw truncDiscreteLaplace
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.of_discrete)]
  rw [tsum_eq_sum (s := Finset.Icc (-(sizeB εs δs : ℤ)) (sizeB εs δs))]
  · rw [Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete), hx, if_true]
    simp [Set.indicator, wt, nrm]
  · intro b hb; simp [hb]

lemma sizeB_pos (εs δs : ℝ) (hεs : 0 < εs) (hδ1 : δs < 1) (hδ0 : 0 < δs) : 1 ≤ sizeB εs δs := by
  unfold sizeB
  apply Nat.one_le_iff_ne_zero.mpr
  apply (Nat.ceil_pos.mpr _).ne'
  apply mul_pos (by positivity)
  apply Real.log_pos
  rw [lt_div_iff₀ hδ0]; linarith

lemma wt_shift (εs : ℝ) (hεs : 0 < εs) (B : ℕ) (z y : ℤ) (h : |(y:ℝ)| ≤ |(z:ℝ)| + 1) :
    wt εs B z ≤ ENNReal.ofReal (Real.exp εs) * wt εs B y := by
  unfold wt
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 < nrm εs B := lt_of_lt_of_le one_pos (nrm_ge_one εs B)
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hn, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h3 : 0 ≤ εs * (|(z:ℝ)| + 1 - |(y:ℝ)|) := mul_nonneg hεs.le (by linarith)
  linarith [h3]

lemma wt_end (εs δs : ℝ) (hεs : 0 < εs) (hδ0 : 0 < δs) (B : ℕ) (hB : B = sizeB εs δs) (z : ℤ)
    (hz : |z| = B) : wt εs B z ≤ ENNReal.ofReal (δs / 4) := by
  have hn : 1 ≤ nrm εs B := nrm_ge_one εs B
  unfold wt
  apply ENNReal.ofReal_le_ofReal
  have : |(z:ℝ)| = B := by rw [← Int.cast_abs, hz]; simp
  rw [this]
  calc Real.exp (-εs * B) / nrm εs B ≤ Real.exp (-εs * B) / 1 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le one_pos hn
    _ = Real.exp (-εs * B) := by simp
    _ ≤ δs / 4 := by
      rw [hB]
      have h1 : Real.log (4 / δs) ≤ εs * (sizeB εs δs : ℝ) := by
        unfold sizeB
        have := Nat.le_ceil ((1 / εs) * Real.log (4 / δs))
        have h2 : (1 / εs) * Real.log (4 / δs) * εs = Real.log (4 / δs) := by field_simp
        nlinarith
      calc Real.exp (-εs * sizeB εs δs) = Real.exp (-(εs * sizeB εs δs)) := by ring_nf
        _ ≤ Real.exp (-Real.log (4 / δs)) := Real.exp_le_exp.mpr (by linarith)
        _ = δs / 4 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

noncomputable def WW (εs : ℝ) (B : ℕ) (z : ℤ) : ENNReal :=
  if z ∈ Finset.Icc (-(B : ℤ)) B then wt εs B z else 0

noncomputable def gg (O : Set ℤ) (y : ℤ) : ENNReal := if y ∈ O then 1 else 0

lemma gg_le (O : Set ℤ) (y : ℤ) : gg O y ≤ 1 := by unfold gg; split_ifs <;> simp

lemma step1 (εs δs : ℝ) (hεs : 0 < εs) (hδ0 : 0 < δs) (B : ℕ) (hB : B = sizeB εs δs) (O : Set ℤ)
    (a z : ℤ) :
    WW εs B z * gg O (a + z) ≤
      ENNReal.ofReal (Real.exp εs) * (WW εs B (z - 1) * gg O (a + z)) +
        (if z = -(B:ℤ) then ENNReal.ofReal δs else 0) := by
  by_cases hz : z ∈ Finset.Icc (-(B : ℤ)) B
  · by_cases hz2 : z = -(B:ℤ)
    · subst hz2
      simp only [if_true]
      refine le_trans ?_ le_add_self
      calc WW εs B (-(B:ℤ)) * gg O (a + -(B:ℤ)) ≤ WW εs B (-(B:ℤ)) * 1 := by gcongr; exact gg_le _ _
        _ = wt εs B (-(B:ℤ)) := by simp [WW]
        _ ≤ ENNReal.ofReal (δs / 4) := wt_end εs δs hεs hδ0 B hB _ (by simp)
        _ ≤ ENNReal.ofReal δs := ENNReal.ofReal_le_ofReal (by linarith)
    · have hz' : z - 1 ∈ Finset.Icc (-(B : ℤ)) B := by
        simp only [Finset.mem_Icc] at hz ⊢; omega
      simp only [hz2, if_false, add_zero, WW, hz, hz', if_true]
      rw [← mul_assoc]
      gcongr
      apply wt_shift εs hεs
      have : ((z - 1 : ℤ) : ℝ) = (z : ℝ) - 1 := by push_cast; ring
      rw [this]
      calc |(z:ℝ) - 1| ≤ |(z:ℝ)| + |(1:ℝ)| := abs_sub _ _
        _ = |(z:ℝ)| + 1 := by simp
  · simp [WW, hz]

lemma step2 (εs δs : ℝ) (hεs : 0 < εs) (hδ0 : 0 < δs) (B : ℕ) (hB : B = sizeB εs δs) (O : Set ℤ)
    (a z : ℤ) :
    WW εs B (z - 1) * gg O (a + z) ≤
      ENNReal.ofReal (Real.exp εs) * (WW εs B z * gg O (a + z)) +
        (if z = (B:ℤ) + 1 then ENNReal.ofReal δs else 0) := by
  by_cases hz : z - 1 ∈ Finset.Icc (-(B : ℤ)) B
  · by_cases hz2 : z = (B:ℤ) + 1
    · rw [if_pos hz2]
      refine le_trans ?_ le_add_self
      have : WW εs B (z - 1) = wt εs B (z-1) := by simp [WW, hz]
      calc WW εs B (z - 1) * gg O (a + z) ≤ WW εs B (z - 1) * 1 := by gcongr; exact gg_le _ _
        _ = wt εs B (z - 1) := by simp [this]
        _ ≤ ENNReal.ofReal (δs / 4) := wt_end εs δs hεs hδ0 B hB _ (by rw [hz2]; simp)
        _ ≤ ENNReal.ofReal δs := ENNReal.ofReal_le_ofReal (by linarith)
    · have hz' : z ∈ Finset.Icc (-(B : ℤ)) B := by
        simp only [Finset.mem_Icc] at hz ⊢; omega
      simp only [hz2, if_false, add_zero, WW, hz, hz', if_true]
      rw [← mul_assoc]
      gcongr
      apply wt_shift εs hεs
      have : ((z - 1 : ℤ) : ℝ) = (z : ℝ) - 1 := by push_cast; ring
      rw [this]
      calc |(z:ℝ)| = |((z:ℝ) - 1) + 1| := by ring_nf
        _ ≤ |(z:ℝ) - 1| + |(1:ℝ)| := abs_add_le _ _
        _ = |(z:ℝ) - 1| + 1 := by simp
  · simp [WW, hz]

theorem indist (εs δs : ℝ) (hεs : 0 < εs) (hδ0 : 0 < δs) (s : ℕ) :
    PFRelease.Indist (sizeEstimateLaw εs δs s) (sizeEstimateLaw εs δs (s + 1)) εs δs := by
  intro O _
  set B := sizeB εs δs with hB
  have hP : sizeEstimateLaw εs δs s O = ∑' z : ℤ, WW εs B z * gg O ((s : ℤ) + B + z) := by
    rw [lawApply]; rfl
  have hQ : sizeEstimateLaw εs δs (s + 1) O = ∑' z : ℤ, WW εs B (z - 1) * gg O ((s : ℤ) + B + z) := by
    rw [lawApply]
    rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun z => WW εs B (z - 1) * gg O ((s : ℤ) + B + z))]
    apply tsum_congr; intro z
    simp only [Equiv.coe_addRight, add_sub_cancel_right, gg, WW]
    push_cast
    have e : (s:ℤ) + B + (z + 1) = (s:ℤ) + 1 + B + z := by ring
    simp only [e]
    rfl
  rw [hP, hQ]
  constructor
  · calc _ ≤ ∑' z : ℤ, (ENNReal.ofReal (Real.exp εs) * (WW εs B (z - 1) * gg O ((s : ℤ) + B + z)) +
          (if z = -(B:ℤ) then ENNReal.ofReal δs else 0)) :=
          ENNReal.tsum_le_tsum fun z => step1 εs δs hεs hδ0 B hB O _ z
      _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq]
  · calc _ ≤ ∑' z : ℤ, (ENNReal.ofReal (Real.exp εs) * (WW εs B z * gg O ((s : ℤ) + B + z)) +
          (if z = (B:ℤ) + 1 then ENNReal.ofReal δs else 0)) :=
          ENNReal.tsum_le_tsum fun z => step2 εs δs hεs hδ0 B hB O _ z
      _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq]

lemma exp_le (εs δs : ℝ) (hεs : 0 < εs) (hδ0 : 0 < δs) :
    Real.exp (-εs * sizeB εs δs) ≤ δs / 4 := by
  have h1 : Real.log (4 / δs) ≤ εs * (sizeB εs δs : ℝ) := by
    unfold sizeB
    have := Nat.le_ceil ((1 / εs) * Real.log (4 / δs))
    have h2 : (1 / εs) * Real.log (4 / δs) * εs = Real.log (4 / δs) := by field_simp
    nlinarith
  calc Real.exp (-εs * sizeB εs δs) = Real.exp (-(εs * sizeB εs δs)) := by ring_nf
    _ ≤ Real.exp (-Real.log (4 / δs)) := Real.exp_le_exp.mpr (by linarith)
    _ = δs / 4 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

lemma tdl_single (εs : ℝ) (B : ℕ) (x : ℤ) (hx : x ∈ Finset.Icc (-(B : ℤ)) B) :
    truncDiscreteLaplace εs B {x} = wt εs B x := by
  unfold truncDiscreteLaplace
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  rw [Finset.sum_eq_single x]
  · simp [wt, nrm, Set.indicator]
  · intro b _ hb; simp [Set.indicator, hb]
  · intro h; exact absurd hx h

theorem chk_app_C_size_estimate (εs δs : ℝ) (hεs : 0 < εs) (hδs0 : 0 < δs) (hδs1 : δs < 1)
    (s : ℕ) :
    (∀ z ∈ Finset.Icc (-(sizeB εs δs : ℤ)) (sizeB εs δs),
      max 1 (s : ℤ) ≤ max 1 ((s : ℤ) + sizeB εs δs + z) ∧
        max 1 ((s : ℤ) + sizeB εs δs + z) ≤ (s : ℤ) + 2 * sizeB εs δs) ∧
    (truncDiscreteLaplace εs (sizeB εs δs) {-(sizeB εs δs : ℤ)} ≤
        ENNReal.ofReal (Real.exp (-εs * sizeB εs δs)) ∧
      truncDiscreteLaplace εs (sizeB εs δs) {(sizeB εs δs : ℤ)} ≤
        ENNReal.ofReal (Real.exp (-εs * sizeB εs δs)) ∧
      Real.exp (-εs * sizeB εs δs) ≤ δs / 4) ∧
    PFRelease.Indist (sizeEstimateLaw εs δs s) (sizeEstimateLaw εs δs (s + 1)) εs δs := by
  have hB := sizeB_pos εs δs hεs hδs1 hδs0
  have hwt : ∀ z : ℤ, wt εs (sizeB εs δs) z ≤ ENNReal.ofReal (Real.exp (-εs * |(z:ℝ)|)) := by
    intro z; unfold wt
    apply ENNReal.ofReal_le_ofReal
    calc _ ≤ Real.exp (-εs * |(z:ℝ)|) / 1 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le one_pos (nrm_ge_one _ _)
      _ = _ := by simp
  refine ⟨?_, ⟨?_, ?_, exp_le εs δs hεs hδs0⟩, indist εs δs hεs hδs0 s⟩
  · intro z hz
    simp only [Finset.mem_Icc] at hz
    constructor <;> omega
  · rw [tdl_single _ _ _ (by simp)]
    refine (hwt _).trans (le_of_eq ?_)
    simp
  · rw [tdl_single _ _ _ (by simp)]
    refine (hwt _).trans (le_of_eq ?_)
    simp

end NodeStableProj.Dev.SizeEst

theorem solution : type_of% @NodeStableProj.Dev.SizeEst.chk_app_C_size_estimate := @NodeStableProj.Dev.SizeEst.chk_app_C_size_estimate
