-- Prove2me | solution 1 for ProRataUC.Sustain.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:09:48.410846+00:00
-- url     : https://prove2.me/submissions/b1c93e38-d29f-4fbf-b372-7360b02f6922

import Mathlib
import Definitions.hex_65.hex_1c.Def_ProRataUC_Sustain_Setting
import Definitions.hex_94.hex_39.Def_ProRataUC_Sustain_Supplement_CoalitionValue
import Definitions.hex_fb.hex_de.Def_ProRataUC_Sustain_Supplement_Core

open ProRataUC
open ProRataUC.Sustain
open ProRataUC.Sustain.Supplement

open ProRataUC.Sustain

/-- Theorem 4, p. 62: if `max_{j∈M} π2j/π1j ≤ λ1/(q2 λ2)`, the core of the coalition value `f`
is non-empty. The ratio presupposes `π1j > 0` for every artist (`hpos`). -/
theorem solution {M : Type*} [Fintype M] [Nonempty M] (s : Setting M) (hs : s.Standing)
    (hpos : ∀ j, 0 < s.pi1 j)
    (h : Finset.univ.sup' Finset.univ_nonempty (fun j => s.pi2 j / s.pi1 j) ≤
      s.lam1 / (s.q2 * s.lam2)) :
    ∃ x : M → ℝ, InCore s x := by
      obtain ⟨hl1, hl12, hq1, hq1', hq2, hq2', hqs, hp1, hp2, hs1, hs2⟩ := hs
      set c := s.lam1 / (s.q2 * s.lam2) with hc
      have hl2 : 0 < s.lam2 := by linarith
      have hqc : s.q2 * s.lam2 * c = s.lam1 := by
        rw [hc]; field_simp
      have hj : ∀ j, s.pi2 j ≤ c * s.pi1 j := by
        intro j
        have h1 : s.pi2 j / s.pi1 j ≤ c :=
          le_trans (Finset.le_sup' (fun j => s.pi2 j / s.pi1 j) (Finset.mem_univ j)) h
        rw [div_le_iff₀ (hpos j)] at h1
        linarith
      have hJ : ∀ J : Finset M, ∑ j ∈ J, s.pi2 j ≤ c * ∑ j ∈ J, s.pi1 j := by
        intro J
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ => hj j)
      have hval : ∀ J : Finset M, coalitionValue s J ≤ s.lam1 * ∑ j ∈ J, s.pi1 j := by
        intro J
        have hP1 : 0 ≤ ∑ j ∈ J, s.pi1 j := Finset.sum_nonneg (fun j _ => hp1 j)
        have hP2 := hJ J
        have hA : 0 ≤ s.lam1 * ∑ j ∈ J, s.pi1 j := mul_nonneg hl1.le hP1
        have hB : s.lam1 * (∑ j ∈ J, s.pi1 j) * s.q1 ≤ s.lam1 * ∑ j ∈ J, s.pi1 j := by
          nlinarith
        have hC : s.lam2 * (∑ j ∈ J, s.pi2 j) * s.q2 ≤ s.lam1 * ∑ j ∈ J, s.pi1 j := by
          have : s.lam2 * (∑ j ∈ J, s.pi2 j) * s.q2 ≤ s.lam2 * s.q2 * (c * ∑ j ∈ J, s.pi1 j) := by
            have := mul_le_mul_of_nonneg_left hP2 (mul_nonneg hl2.le hq2.le)
            linarith
          calc _ ≤ _ := this
            _ = (s.q2 * s.lam2 * c) * ∑ j ∈ J, s.pi1 j := by ring
            _ = _ := by rw [hqc]
        have hD : min (s.lam1 * ∑ j ∈ J, s.pi1 j) (s.lam2 * ∑ j ∈ J, s.pi2 j) * (s.q1 + s.q2)
            ≤ s.lam1 * ∑ j ∈ J, s.pi1 j := by
          rw [hqs, mul_one]; exact min_le_left _ _
        unfold coalitionValue
        exact max_le (max_le hA hB) (max_le hC hD)
      refine ⟨fun j => s.lam1 * s.pi1 j, ?_, ?_⟩
      · intro J
        rw [← Finset.mul_sum]
        exact hval J
      · apply le_antisymm
        · rw [← Finset.mul_sum]; exact hval _
        · rw [← Finset.mul_sum, hs1, mul_one]
          unfold coalitionValue
          rw [hs1, hs2, hqs]
          apply le_max_of_le_right
          apply le_max_of_le_right
          rw [mul_one, mul_one, mul_one, min_eq_left (by linarith)]
