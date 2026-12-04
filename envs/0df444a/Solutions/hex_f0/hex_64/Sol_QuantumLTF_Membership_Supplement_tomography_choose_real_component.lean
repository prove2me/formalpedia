-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.tomography_choose_real_component
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:39:06.213879+00:00
-- url     : https://prove2.me/submissions/dcc6fb42-6b6d-4791-8b30-1dd7da3595e5

import Mathlib

set_option autoImplicit false
theorem solution {n : ℕ}
    (w x y : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1)
    (α β δ : ℝ) (hphase : α^2 + β^2 = 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/12)
    (hx : ‖x - α • w‖ ≤ δ) (hy : ‖y - β • w‖ ≤ δ) :
    let r := if ‖y‖ ≤ ‖x‖ then x else y
    r ≠ 0 ∧ ∃ flip : Bool,
      ‖(if flip then -NormedSpace.normalize r else NormedSpace.normalize r) - w‖ ≤ 4*δ := by
  have norm_discrepancy (w v : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1)
      (c δ : ℝ) (hv : ‖v-c • w‖ ≤ δ) : abs (‖v‖ - |c|) ≤ δ := by
    have hc : ‖c • w‖ = |c| := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
    rw [← hc]
    exact (abs_norm_sub_norm_le v (c • w)).trans hv
  
  have normalized_close (w v : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1)
      (c δ : ℝ) (hc : 1/2 ≤ c) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/12)
      (hv : ‖v-c • w‖ ≤ δ) : ‖NormedSpace.normalize v - w‖ ≤ 4*δ := by
    have hcpos : 0 < c := by linarith
    have hci : 0 < c⁻¹ := inv_pos.mpr hcpos
    have hdisc := norm_discrepancy w v hw c δ hv
    rw [abs_of_pos hcpos] at hdisc
    have hnorm : 0 < ‖v‖ := by linarith [(abs_le.mp hdisc).1]
    have hfirst : ‖NormedSpace.normalize v - c⁻¹ • v‖ = c⁻¹ * |‖v‖ - c| := by
      change ‖‖v‖⁻¹ • v - c⁻¹ • v‖ = _
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hleft : |‖v‖⁻¹ - c⁻¹| * ‖v‖ = |1 - c⁻¹ * ‖v‖| := by
        calc
          _ = |(‖v‖⁻¹ - c⁻¹) * ‖v‖| := by rw [abs_mul, abs_of_pos hnorm]
          _ = _ := by rw [sub_mul, inv_mul_cancel₀ hnorm.ne']
      rw [hleft]
      have hright : c⁻¹ * |‖v‖ - c| = |c⁻¹ * (‖v‖ - c)| := by
        rw [abs_mul, abs_of_pos hci]
      rw [hright]
      have hprod : c⁻¹ * (‖v‖-c) = -(1-c⁻¹*‖v‖) := by
        rw [mul_sub, inv_mul_cancel₀ hcpos.ne']
        ring
      rw [hprod, abs_neg]
    have hsecond : ‖c⁻¹ • v - w‖ = c⁻¹ * ‖v-c • w‖ := by
      have he : c⁻¹ • (v-c • w) = c⁻¹ • v - w := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
      rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos hci]
    have hib : c⁻¹ ≤ 2 := by
      rw [← one_div]
      apply (div_le_iff₀ hcpos).mpr
      linarith
    calc
      ‖NormedSpace.normalize v - w‖ ≤ ‖NormedSpace.normalize v - c⁻¹ • v‖ +
        ‖c⁻¹ • v - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = c⁻¹ * |‖v‖-c| + c⁻¹ * ‖v-c • w‖ := by rw [hfirst, hsecond]
      _ ≤ 4*δ := by
        have h₁ := mul_le_mul_of_nonneg_left hdisc hci.le
        have h₂ := mul_le_mul_of_nonneg_left hv hci.le
        have h₃ := mul_le_mul_of_nonneg_right hib hδ
        linarith
  
  have large_component (w x y : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1)
      (c d δ : ℝ) (hphase : c^2+d^2=1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/12)
      (hx : ‖x-c • w‖ ≤ δ) (hy : ‖y-d • w‖ ≤ δ) (hchoose : ‖y‖ ≤ ‖x‖) :
      x ≠ 0 ∧ ∃ flip : Bool,
        ‖(if flip then -NormedSpace.normalize x else NormedSpace.normalize x) - w‖ ≤ 4*δ := by
    have hdx := abs_le.mp (norm_discrepancy w x hw c δ hx)
    have hdy := abs_le.mp (norm_discrepancy w y hw d δ hy)
    have hs : (2/3:ℝ) ≤ |c| ∨ (2/3:ℝ) ≤ |d| := by
      by_contra! h
      have hc : |c|^2 ≤ (2/3:ℝ)^2 := by
        gcongr
        exact h.1.le
      have hd : |d|^2 ≤ (2/3:ℝ)^2 := by
        gcongr
        exact h.2.le
      rw [sq_abs] at hc hd
      linarith
    have habs : 1/2 ≤ |c| := by
      rcases hs with h | h <;> linarith [hdx.2, hdy.1]
    have hnorm : 0 < ‖x‖ := by linarith [hdx.1]
    refine ⟨norm_pos_iff.mp hnorm,?_⟩
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc] at habs
      exact ⟨false, normalized_close w x hw c δ habs hδ hδ' hx⟩
    · rw [abs_of_neg (lt_of_not_ge hc)] at habs
      have hneg : ‖(-x)-(-c) • w‖ ≤ δ := by
        have he : (-x)-(-c) • w = -(x-c • w) := by
          rw [neg_smul]
          abel
        rw [he, norm_neg]
        exact hx
      refine ⟨true,?_⟩
      have hb := normalized_close w (-x) hw (-c) δ habs hδ hδ' hneg
      change ‖-(‖x‖⁻¹ • x) - w‖ ≤ _
      change ‖‖-x‖⁻¹ • (-x) - w‖ ≤ _ at hb
      simpa only [norm_neg, smul_neg] using hb
  
  dsimp only
  split_ifs with h
  · exact large_component w x y hw α β δ hphase hδ hδ' hx hy h
  · exact large_component w y x hw β α δ (by rwa [add_comm]) hδ hδ' hy hx (le_of_not_ge h)
