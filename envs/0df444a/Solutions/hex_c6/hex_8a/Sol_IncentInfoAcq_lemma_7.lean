-- Prove2me | solution 1 for IncentInfoAcq.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:42:14.473024+00:00
-- url     : https://prove2.me/submissions/40593c58-90d9-4f62-b95c-63eb840e2f22

import Mathlib
import Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

import Theorems.hex_d7.hex_8b.Thm_IncentInfoAcq_etaInv_finite
import Theorems.hex_b9.hex_0a.Thm_IncentInfoAcq_lemma_1

open IncentInfoAcq MeasureTheory Set Filter Topology

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEA : IncreasingElasticityAbove ϕ 1)
    (x1 x2 : ℝ) (h1 : etaInv ϕ 1 < x1) (h12 : x1 < x2) (l' : ℝ) (hl0 : -1 ≤ l') (hl1 : l' < 1) :
    ϕ x2 * ϕ (l' * x1) ≤ ϕ (l' * x2) * ϕ x1 := by
  obtain ⟨_,⟨w,hw,hwe⟩,hpos⟩ := etaInv_finite ϕ hϕ
  have hx := hpos.trans h1
  have hy := hx.trans h12
  have hm := hϕ.2.2.2.2.2
  have hn := hϕ.2.1
  rcases (hn x2).eq_or_lt with hz|hp
  · rw [← hz, zero_mul]
    exact mul_nonneg (hn _) (hn _)
  have hp1 := hp.trans_le (hm hx.le hy.le h12.le)
  by_cases hz : l' = 0
  · simp only [hz, zero_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hm hx.le hy.le h12.le) (hn 0)
  have hl := abs_pos.mpr hz
  have hlu := abs_le.mpr ⟨hl0,hl1.le⟩
  have hset : {x : ℝ | 0 ≤ x ∧ ((1 : ℝ) : EReal) < eta ϕ x}.Nonempty := ⟨w,hw.le,by simpa using hwe⟩
  obtain ⟨v,hv,hvx⟩ := exists_lt_of_csInf_lt hset h1
  have hvp : 0 < v := (hpos.trans_le (csInf_le ⟨0, fun _ h => h.1⟩ hv))
  have hmono : MonotoneOn (fun μ => sigDens ϕ |l'| 0 μ / sigDens ϕ 1 0 μ) (Icc x1 x2) := by
    apply ((lemma_1 ϕ hϕ).2.2 |l'| 1 x1 x2 hl.le hlu hx h12 ?_).mpr
    · intro μ hμ
      have hμp := hx.trans_le hμ.1
      rw [mul_one]
      have hη : ((1 : ℝ) : EReal) ≤ eta ϕ μ := by
        have h := (le_max_left _ _).trans (hIEA hvp hμp (hvx.le.trans hμ.1))
        exact (le_max_iff.mp h).resolve_right (not_le.mpr hv.2) |>.trans' hv.2.le
      have h := hIEA (mul_pos hμp hl) hμp (mul_le_of_le_one_right hμp.le hlu)
      dsimp only at h
      rw [max_eq_left hη] at h
      exact (le_max_left _ _).trans h
    · intro μ hμ
      rw [mul_one]
      exact hp.trans_le (hm (hx.le.trans hμ.1) hy.le hμ.2)
  have h := hmono (left_mem_Icc.mpr h12.le) (right_mem_Icc.mpr h12.le) h12.le
  have he (x : ℝ) : ϕ (x * |l'|) = ϕ (l' * x) := by
    rcases le_total 0 l' with h|h
    · rw [abs_of_nonneg h, mul_comm]
    · rw [abs_of_nonpos h, mul_neg, hϕ.2.2.2.2.1, mul_comm]
  simp only [sigDens, sub_zero, mul_one, mul_div_mul_left _ _ hx.ne', mul_div_mul_left _ _ hy.ne', he] at h
  rw [mul_comm]
  exact (div_le_div_iff₀ hp1 hp).mp h
