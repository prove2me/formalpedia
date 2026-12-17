-- Prove2me | solution 1 for TeleDriving.AsymLimited.appD1_H_unimodal
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:45:34.349516+00:00
-- url     : https://prove2.me/submissions/202634d3-7321-445f-b983-8b14d8291cd0

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
import Definitions.hex_a0.hex_6a.Def_TeleDriving_AsymLimited_Aux

open Set TeleDriving.AsymLimited

namespace TeleSolB

/-- `F y = (M - y²) y / (y + 1)`. -/
noncomputable def F (M : ℝ) (y : ℝ) : ℝ := (M * y - y ^ 3) / (y + 1)

lemma hasDerivAt_F (M y : ℝ) (hy : 0 < y) :
    HasDerivAt (F M) ((M - 2 * y ^ 3 - 3 * y ^ 2) / (y + 1) ^ 2) y := by
  have h1 := ((hasDerivAt_id y).const_mul M).sub (hasDerivAt_pow 3 y)
  have h2 : HasDerivAt (fun y : ℝ => y + 1) 1 y := (hasDerivAt_id y).add_const 1
  have := h1.div h2 (by linarith)
  refine this.congr_deriv ?_
  simp only [id, Pi.sub_apply]
  field_simp
  ring

lemma F_mono (M a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hpos : ∀ y, a < y → y < b → 0 < M - 2 * y ^ 3 - 3 * y ^ 2) :
    StrictMonoOn (F M) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro y hy
    exact (hasDerivAt_F M y (by linarith [hy.1])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hasDerivAt_F M y (by linarith [hy.1])).deriv]
    exact div_pos (hpos y hy.1 hy.2) (pow_pos (by linarith [hy.1]) 2)

lemma F_anti (M a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hneg : ∀ y, a < y → y < b → M - 2 * y ^ 3 - 3 * y ^ 2 < 0) :
    StrictAntiOn (F M) (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
  · intro y hy
    exact (hasDerivAt_F M y (by linarith [hy.1])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hasDerivAt_F M y (by linarith [hy.1])).deriv]
    exact div_neg_of_neg_of_pos (hneg y hy.1 hy.2) (pow_pos (by linarith [hy.1]) 2)

end TeleSolB

open TeleSolB in
theorem solution (s : ℝ) (hs : 0 < s) (lam : ℝ) (hlam : 0 < lam) (m : ℕ) (hm : 4 < m) :
    ∃ nstar ∈ Set.Ioo (0 : ℝ) m,
      StrictMonoOn (H s lam m) (Set.Icc 0 nstar) ∧
      StrictAntiOn (H s lam m) (Set.Icc nstar (m : ℝ)) := by
  have hm' : (4 : ℝ) < m := by exact_mod_cast hm
  set M : ℝ := (m : ℝ) + 1 with hMdef
  -- H in terms of y = √(M - x)
  have hH : ∀ x : ℝ, x ≤ m → H s lam m x = F M (Real.sqrt (M - x)) / (lam * s) := by
    intro x hx
    have hy : 0 < Real.sqrt (M - x) := Real.sqrt_pos.2 (by rw [hMdef]; linarith)
    have hsq : Real.sqrt (M - x) ^ 2 = M - x := Real.sq_sqrt (by rw [hMdef]; linarith)
    unfold H TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes F
    have e1 : (m : ℝ) - x + 1 = M - x := by rw [hMdef]; ring
    rw [e1]
    have h3 : Real.sqrt (M - x) ^ 3 = Real.sqrt (M - x) * (M - x) := by rw [pow_succ, hsq]; ring
    rw [h3]
    have hx' : x = M - Real.sqrt (M - x) ^ 2 := by rw [hsq]; ring
    generalize Real.sqrt (M - x) = y at hy hx' ⊢
    rw [hx']
    field_simp
    ring
  -- the peak y*
  set p : ℝ → ℝ := fun y => 2 * y ^ 3 + 3 * y ^ 2 with hp
  have hsM : 1 < Real.sqrt M := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by rw [hMdef]; linarith)
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt (by rw [hMdef]; linarith)
  have hp1 : p 1 < M := by simp only [hp]; rw [hMdef]; linarith
  have hpM : M < p (Real.sqrt M) := by
    simp only [hp]
    have h3 : Real.sqrt M ^ 3 = Real.sqrt M * M := by rw [pow_succ, hsqM]; ring
    rw [h3, hsqM]
    nlinarith
  have hpcont : ContinuousOn p (Icc 1 (Real.sqrt M)) := by
    simp only [hp]; fun_prop
  obtain ⟨ys, hys, hpys⟩ := intermediate_value_Icc hsM.le hpcont ⟨hp1.le, hpM.le⟩
  have hys1 : 1 < ys := by
    rcases eq_or_lt_of_le hys.1 with h | h
    · rw [← h] at hpys; linarith
    · exact h
  have hysM : ys < Real.sqrt M := by
    rcases eq_or_lt_of_le hys.2 with h | h
    · rw [h] at hpys; linarith
    · exact h
  have pmono : StrictMonoOn p (Ici 0) := by
    intro a ha b _ hab
    simp only [hp]
    have ha' : (0:ℝ) ≤ a := ha
    nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hab)]
  set xs := M - ys ^ 2 with hxs
  have hys2 : 1 < ys ^ 2 := by nlinarith
  have hys2M : ys ^ 2 < M := by
    have := pow_lt_pow_left₀ hysM (by linarith) (two_ne_zero)
    rwa [hsqM] at this
  refine ⟨xs, ⟨by rw [hxs]; linarith, by rw [hxs, hMdef]; linarith⟩, ?_, ?_⟩
  · -- increasing on [0, xs]: y = √(M - x) decreases from √M to ys, F decreasing there
    have hanti := F_anti M ys (Real.sqrt M) (by linarith) hysM.le (by
      intro y hy1 _
      have := pmono (show ys ∈ Ici (0:ℝ) by simp only [mem_Ici]; linarith)
        (show y ∈ Ici (0:ℝ) by simp only [mem_Ici]; linarith) hy1
      simp only [hp] at this hpys
      linarith)
    intro a ha b hb hab
    have hxsm : xs ≤ m := by rw [hxs, hMdef]; linarith
    rw [hH a (by linarith [ha.2]), hH b (by linarith [hb.2])]
    apply div_lt_div_of_pos_right _ (by positivity)
    apply hanti
    · constructor
      · rw [show ys = Real.sqrt (ys ^ 2) by rw [Real.sqrt_sq (by linarith)]]
        exact Real.sqrt_le_sqrt (by linarith [hb.2])
      · exact Real.sqrt_le_sqrt (by linarith [hb.1])
    · constructor
      · rw [show ys = Real.sqrt (ys ^ 2) by rw [Real.sqrt_sq (by linarith)]]
        exact Real.sqrt_le_sqrt (by linarith [ha.2, hab])
      · exact Real.sqrt_le_sqrt (by linarith [ha.1])
    · exact Real.sqrt_lt_sqrt (by linarith [hb.2]) (by linarith)
  · -- decreasing on [xs, m]: y decreases from ys to 1, F increasing there
    have hmono := F_mono M 1 ys (by norm_num) hys1.le (by
      intro y hy1 hy2
      have := pmono (show y ∈ Ici (0:ℝ) by simp only [mem_Ici]; linarith)
        (show ys ∈ Ici (0:ℝ) by simp only [mem_Ici]; linarith) hy2
      simp only [hp] at this hpys
      linarith)
    intro a ha b hb hab
    rw [hH a ha.2, hH b hb.2]
    apply div_lt_div_of_pos_right _ (by positivity)
    apply hmono
    · constructor
      · rw [show (1:ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by rw [hMdef]; linarith [hb.2])
      · rw [show ys = Real.sqrt (ys ^ 2) by rw [Real.sqrt_sq (by linarith)]]
        exact Real.sqrt_le_sqrt (by linarith [hb.1])
    · constructor
      · rw [show (1:ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by rw [hMdef]; linarith [ha.2, hab, hb.2])
      · rw [show ys = Real.sqrt (ys ^ 2) by rw [Real.sqrt_sq (by linarith)]]
        exact Real.sqrt_le_sqrt (by linarith [ha.1])
    · exact Real.sqrt_lt_sqrt (by rw [hMdef]; linarith [hb.2]) (by linarith)
