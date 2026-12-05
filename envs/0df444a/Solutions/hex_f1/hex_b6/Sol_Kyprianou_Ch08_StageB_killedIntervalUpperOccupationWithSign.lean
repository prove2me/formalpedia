-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.killedIntervalUpperOccupationWithSign
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:58:27.888336+00:00
-- url     : https://prove2.me/submissions/167ab913-49cd-4a00-bee2-d5f9c007ae7b

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal

private theorem primitive_zero_left (W : ℝ → ℝ) (hm : Monotone W)
    (hz : ∀ z < 0, W z = 0) (a b : ℝ) (ha : a ≤ 0) :
    (∫ z in a..b, W z) = ∫ z in (0 : ℝ)..max b 0, W z := by
  have neg_int (z : ℝ) (h : z ≤ 0) : (∫ t in z..0, W t) = 0 := by
    rw [intervalIntegral.integral_of_le h, ← restrict_Ioo_eq_restrict_Ioc]
    have he : (∫ t in Ioo z 0, W t) = ∫ t in Ioo z 0, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo (fun t ht => hz t ht.2)
    simpa using he
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb, ← intervalIntegral.integral_add_adjacent_intervals
      (hm.intervalIntegrable (μ := volume) (a := a) (b := 0)) (hm.intervalIntegrable (μ := volume) (a := 0) (b := b)), neg_int a ha, zero_add]
  · have hbb : b ≤ 0 := le_of_not_ge hb
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hm.intervalIntegrable (μ := volume) (a := a) (b := b)) (hm.intervalIntegrable (μ := volume) (a := b) (b := 0))
    rw [neg_int a ha, neg_int b hbb, add_zero] at h
    simpa [max_eq_right hbb] using h

/-- The occupation measure of an ordinary killed interval at reserves at
least a-y is the difference of two primitives of the scale function. -/
theorem solution (W : ℝ → ℝ) (hW : Monotone W) (h0 : ∀ z < 0, W z = 0)
    (a x y d : ℝ) (hx : 0 ≤ x) (_hxa : x ≤ a) (hy : 0 ≤ y) (hya : y ≤ a) (hd : 0 ≤ d)
    (hD : ∀ t ∈ Icc (0 : ℝ) (a+d), 0 ≤
      W (a-x) * W (a+d-t) / W (a+d) - W (a-x-t)) :
    let J := fun z : ℝ => ∫ t in (0 : ℝ)..z, W t
    let V := (volume.restrict (Icc (0 : ℝ) (a+d))).withDensity
      (fun t => ENNReal.ofReal (W (a-x) * W (a+d-t) / W (a+d) - W (a-x-t)))
    let G := W (a-x) * J (y+d) / W (a+d) - J (max (y-x) 0)
    0 ≤ G ∧ V (Ici (a-y)) = ENNReal.ofReal G := by
  intro J V G
  let b := a + d
  let r := a - x
  let l := a - y
  let C := W r / W b
  let D := fun t : ℝ => C * W (b-t) - W (r-t)
  have hN : Set.Icc l b ⊆ Set.Icc (0 : ℝ) b := fun _ h => ⟨(sub_nonneg.mpr hya).trans h.1, h.2⟩
  have hEq (t : ℝ) : D t = W r * W (b-t) / W b - W (r-t) := by
    simp [D, C, div_mul_eq_mul_div]
  have hn : ∀ t ∈ Icc l b, 0 ≤ D t := by
    intro t ht
    exact (hEq t).symm ▸ hD t (hN ht)
  have hlb : l ≤ b := by dsimp [l,b]; linarith
  have hDInt : IntervalIntegrable D volume l b := by
    have hint (z : ℝ) : IntervalIntegrable (fun t => W (z-t)) volume l b :=
      (hW.comp_antitone (fun i j h => sub_le_sub_left h _)).intervalIntegrable
    exact ((hint b).const_mul C).sub (hint r)
  have hs : Ici l ∩ Icc (0 : ℝ) b = Icc l b := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(sub_nonneg.mpr hya).trans h.1,h.2⟩⟩
  have hdiff : (∫ t in l..b, D t) = C * J (y+d) - J (max (y-x) 0) := by
    have hint (z : ℝ) : IntervalIntegrable (fun t => W (z-t)) volume l b :=
      (hW.comp_antitone (fun i j h => sub_le_sub_left h _)).intervalIntegrable
    unfold D
    rw [intervalIntegral.integral_sub ((hint b).const_mul C) (hint r), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left,
      sub_self, primitive_zero_left W hW h0 (r-b) (r-l) (by dsimp [r,b]; linarith)]
    have hby : b-l = y+d := by dsimp [b,l]; linarith
    have hrl : r-l = y-x := by dsimp [r,l]; linarith
    rw [hby, hrl]
  have hV : V = (volume.restrict (Icc (0 : ℝ) b)).withDensity (fun t => ENNReal.ofReal (D t)) := by
    dsimp [V,b,r]
    congr 1
    funext t
    rw [hEq]
  have hG : G = ∫ t in l..b, D t := by
    rw [hdiff]
    simp [G,C,r,b,div_mul_eq_mul_div]
  refine ⟨?_, ?_⟩
  · rw [hG]
    exact intervalIntegral.integral_nonneg hlb (fun t ht => hn t ht)
  change V (Ici l) = _
  rw [hV, withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    hs, ← restrict_Ioc_eq_restrict_Icc, ← ofReal_integral_eq_lintegral_ofReal hDInt.1
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hn t ⟨ht.1.le,ht.2⟩),
    ← intervalIntegral.integral_of_le hlb, hG]
