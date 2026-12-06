-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.logCoordinatesOfUnitWeightHinge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:35:04.616519+00:00
-- url     : https://prove2.me/submissions/00ad2894-980e-42ab-8451-713a03fce437

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Set Filter
open scoped Topology
set_option autoImplicit false

/-- Change from a unit-strike payoff hinge to log-price. Increasing
exponential stock price preserves the two sides; the inverse exponential
used for the capped upward reward reverses them. -/
theorem solution (H : ℝ → ℝ) (m K p : ℝ) (hm : 0 < m) (hK : 0 < K)
    (hConv : ConvexOn ℝ (Set.univ : Set ℝ) H) (hCont : Continuous H)
    (hAff : ∀ y : ℝ, y ≤ 1 → H y = 1 - y*m)
    (hRight : HasDerivWithinAt H (-m + p) (Set.Ici 1) 1) :
    let z := Real.log (K*m)
    let z' := -Real.log m
    let V := fun x : ℝ => K*H (Real.exp x / (K*m))
    let U := fun x : ℝ => H (Real.exp (-x) / m)
    ConvexOn ℝ (Set.Ioi 0) (fun y => V (Real.log y)) ∧
      Continuous V ∧
      HasDerivWithinAt V (-Real.exp z) (Set.Iic z) z ∧
      HasDerivWithinAt V (-Real.exp z + K*p) (Set.Ici z) z ∧
      Continuous U ∧
      HasDerivWithinAt U (m-p) (Set.Iic z') z' ∧
      HasDerivWithinAt U m (Set.Ici z') z' := by
  intro z z' V U
  let g := fun x : ℝ => Real.exp x / (K*m)
  let j := fun x : ℝ => Real.exp (-x) / m
  have hkm : 0 < K*m := mul_pos hK hm
  have hz : Real.exp z = K*m := Real.exp_log hkm
  have hz' : Real.exp (-z') = m := by simpa only [z', neg_neg] using Real.exp_log hm
  have hg : g z = 1 := by simp [g, hz, hkm.ne']
  have hj : j z' = 1 := by simp [j, hz', hm.ne']
  have hgd : HasDerivAt g 1 z := by
    simpa only [g, hz, div_self hkm.ne'] using (Real.hasDerivAt_exp z).div_const (K*m)
  have hjd : HasDerivAt j (-1) z' := by
    have h := ((Real.hasDerivAt_exp (-z')).comp z' ((hasDerivAt_id z').neg)).div_const m
    simpa only [j, Function.comp_def, id_eq, hz', mul_neg, mul_one, neg_div,
      div_self hm.ne'] using h
  have hgl : MapsTo g (Iic z) (Iic 1) := fun x hx => by
    change Real.exp x / (K*m) ≤ 1
    rw [div_le_one hkm, ← hz]
    exact Real.exp_le_exp.mpr hx
  have hgr : MapsTo g (Ici z) (Ici 1) := fun x hx => by
    change 1 ≤ Real.exp x / (K*m)
    rw [le_div_iff₀ hkm, one_mul, ← hz]
    exact Real.exp_le_exp.mpr hx
  have hjl : MapsTo j (Iic z') (Ici 1) := fun x hx => by
    change 1 ≤ Real.exp (-x) / m
    rw [le_div_iff₀ hm, one_mul, ← hz']
    exact Real.exp_le_exp.mpr (neg_le_neg hx)
  have hjr : MapsTo j (Ici z') (Iic 1) := fun x hx => by
    change Real.exp (-x) / m ≤ 1
    rw [div_le_one hm, ← hz']
    exact Real.exp_le_exp.mpr (neg_le_neg hx)
  have hLeft : HasDerivWithinAt H (-m) (Iic 1) 1 := by
    have hd : HasDerivAt (fun y : ℝ => 1 - y*m) (-m) 1 := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id (1 : ℝ)).mul_const m).const_sub 1
    exact hd.hasDerivWithinAt.congr_of_mem (fun y hy => hAff y hy) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : 0 < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
    have hxy' : 0 < a*x+b*y := by simpa only [smul_eq_mul] using hxy
    simp only [V, smul_eq_mul, Real.exp_log hx, Real.exp_log hy, Real.exp_log hxy']
    have hcc := hConv.2 (mem_univ (x/(K*m))) (mem_univ (y/(K*m))) ha hb hab
    simp only [smul_eq_mul] at hcc
    rw [show (a*x+b*y)/(K*m) = a*(x/(K*m))+b*(y/(K*m)) by ring]
    calc
      K * H (a * (x / (K*m)) + b * (y / (K*m))) ≤
          K * (a * H (x/(K*m)) + b * H (y/(K*m))) :=
        mul_le_mul_of_nonneg_left hcc hK.le
      _ = _ := by ring
  · exact continuous_const.mul (hCont.comp (Real.continuous_exp.div_const _))
  · have hD : HasDerivWithinAt V (K * ((-m) * 1)) (Iic z) z :=
      (hLeft.comp_of_eq z hgd.hasDerivWithinAt hgl hg.symm).const_mul K
    rw [show K * ((-m) * 1) = -Real.exp z by rw [hz]; ring] at hD
    exact hD
  · have hD : HasDerivWithinAt V (K * ((-m+p) * 1)) (Ici z) z :=
      (hRight.comp_of_eq z hgd.hasDerivWithinAt hgr hg.symm).const_mul K
    rw [show K * ((-m+p) * 1) = -Real.exp z + K*p by rw [hz]; ring] at hD
    exact hD
  · exact hCont.comp ((Real.continuous_exp.comp continuous_neg).div_const _)
  · have hD : HasDerivWithinAt U ((-m+p) * (-1)) (Iic z') z' :=
      hRight.comp_of_eq z' hjd.hasDerivWithinAt hjl hj.symm
    rw [show (-m+p) * (-1) = m-p by ring] at hD
    exact hD
  · have hD : HasDerivWithinAt U ((-m) * (-1)) (Ici z') z' :=
      hLeft.comp_of_eq z' hjd.hasDerivWithinAt hjr hj.symm
    rw [show (-m) * (-1) = m by ring] at hD
    exact hD
