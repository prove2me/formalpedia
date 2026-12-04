-- Prove2me | solution 1 for EffRobustLearn.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:01:40.120253+00:00
-- url     : https://prove2.me/submissions/129249fb-b699-453f-87b8-5ed0f01d78e1

import Mathlib
import Definitions.hex_f0.hex_c5.Def_EffRobustLearn_errD
import Definitions.hex_c3.hex_63.Def_EffRobustLearn_certificate
import Definitions.hex_a6.hex_16.Def_EffRobustLearn_gVec

open EffRobustLearn

namespace EffRobustLearnAux

theorem inp_term (b : Bool) (u c N : ℝ) (hN : 0 < N) :
    (1 / (2 * N)) * ((|u| + pm b * u - 2 * pm b * c) / (2 + |u| + pm b * u)) =
      (1 / (2 * N)) * ((|u| + pm b * u - 2 * pm b * 0) / (2 + |u| + pm b * u)) -
        (pm b * (2 + |u|) - u) / (4 * N * (1 + |u|)) * c := by
  obtain ⟨a, ha, hu⟩ : ∃ a : ℝ, 0 ≤ a ∧ (u = a ∨ u = -a) := by
    rcases le_total 0 u with h | h
    · exact ⟨u, h, Or.inl rfl⟩
    · exact ⟨-u, by linarith, Or.inr (by ring)⟩
  have h1 : (1 + a) ≠ 0 := by positivity
  have h2 : (2 + a + a) ≠ 0 := by positivity
  have h3 : (2 + a + -a) ≠ 0 := by norm_num
  have h4 : (2 + a - a) ≠ 0 := by norm_num
  have hN' : N ≠ 0 := hN.ne'
  rcases hu with rfl | rfl
  · rw [abs_of_nonneg ha]
    cases b <;> simp [pm] <;> field_simp <;> ring
  · rw [abs_neg, abs_of_nonneg ha]
    cases b <;> simp [pm] <;> field_simp <;> ring

end EffRobustLearnAux

theorem solution {X : Type*} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (μ h : X → ℝ)
    (Sinp : Fin n → X × Bool) (Sref : Fin m → X) :
    ∃ Ct : ℝ, ∀ c : X → ℝ,
      errHat Sref h c - certificate c μ Sinp Sref =
        Ct + inner ℝ (gVec μ h Sinp Sref) (evalVec c Sinp Sref) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨errHat Sref h 0 - certificate 0 μ Sinp Sref, fun c => ?_⟩
  have hinner : inner ℝ (gVec μ h Sinp Sref) (evalVec c Sinp Sref) =
      (∑ i, (pm (Sinp i).2 * (2 + |μ (Sinp i).1|) - μ (Sinp i).1) /
        (4 * (n : ℝ) * (1 + |μ (Sinp i).1|)) * c (Sinp i).1) +
      ∑ j, (1 / (2 * (m : ℝ))) * (μ (Sref j) / (1 + |μ (Sref j)|) - h (Sref j)) * c (Sref j) := by
    simp [gVec, evalVec, PiLp.inner_apply, Fintype.sum_sum_type, mul_comm]
  have hQ : (1 / (2 * (n : ℝ))) * ∑ i, (|μ (Sinp i).1| + pm (Sinp i).2 * μ (Sinp i).1
        - 2 * pm (Sinp i).2 * c (Sinp i).1) / (2 + |μ (Sinp i).1| + pm (Sinp i).2 * μ (Sinp i).1) =
      (1 / (2 * (n : ℝ))) * ∑ i, (|μ (Sinp i).1| + pm (Sinp i).2 * μ (Sinp i).1
        - 2 * pm (Sinp i).2 * 0) / (2 + |μ (Sinp i).1| + pm (Sinp i).2 * μ (Sinp i).1) -
      ∑ i, (pm (Sinp i).2 * (2 + |μ (Sinp i).1|) - μ (Sinp i).1) /
        (4 * (n : ℝ) * (1 + |μ (Sinp i).1|)) * c (Sinp i).1 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => EffRobustLearnAux.inp_term _ _ _ _ hn'
  have hPR : (1 / (m : ℝ)) * ∑ j, (1 - h (Sref j) * c (Sref j)) / 2 +
        (1 / (2 * (m : ℝ))) * ∑ j, (c (Sref j) * μ (Sref j) - 1) / (1 + |μ (Sref j)|) =
      (1 / (m : ℝ)) * ∑ j, (1 - h (Sref j) * 0) / 2 +
        (1 / (2 * (m : ℝ))) * ∑ j, ((0 : ℝ) * μ (Sref j) - 1) / (1 + |μ (Sref j)|) +
      ∑ j, (1 / (2 * (m : ℝ))) * (μ (Sref j) / (1 + |μ (Sref j)|) - h (Sref j)) * c (Sref j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (1 + |μ (Sref j)|) ≠ 0 := by positivity
    field_simp
    ring
  rw [hinner]
  unfold errHat certificate
  simp only [Pi.zero_apply]
  linarith [hQ, hPR]
