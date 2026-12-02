-- Prove2me | solution 1 for RieszMF.Global.remark_5_13
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:48:53.693906+00:00
-- url     : https://prove2.me/submissions/66805f7e-d825-40bb-bf1b-678a611cc647
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bb.hex_56.Def_RieszMF_Global_Setting
import Theorems.hex_52.hex_6f.Thm_RieszMF_Global_proposition_5_12

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace R513

/-- A bounded probability density has positive `L^∞` norm. -/
lemma supNorm_pos {d : ℕ} {μ : RieszMF.Linear.E d → ℝ} (hμ : RieszMF.Global.IsProbDensity μ) :
    0 < RieszMF.Global.supNorm μ := by
  rcases (ENNReal.toReal_nonneg (a := eLpNorm μ ⊤ volume)).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 : eLpNorm μ ⊤ volume = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h.symm with h' | h'
      · exact h'
      · exact absurd h' hμ.1.eLpNorm_lt_top.ne
    have hae : μ =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hμ.1.aestronglyMeasurable (by simp)).1 h0
    have : ∫ x, μ x = 0 := by rw [integral_congr_ae hae]; simp
    rw [hμ.2.2.2] at this
    exact one_ne_zero this

end R513

theorem solution :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → (d : ℝ) - 2 < s → s < (d : ℝ) →
    ∀ h : RieszMF.Linear.E d → ℝ, RieszMF.Linear.AssumpI h → RieszMF.Global.GloballySuperharmonic h →
      RieszMF.Linear.AssumpIV d s h →
    ∀ (m : ℕ), 0 < m → ∀ G : RieszMF.Linear.E (d + m) → ℝ, RieszMF.Global.IsGlobalExtension d m h s G →
    ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 0 < N →
    ∀ x : Fin N → RieszMF.Linear.E d, Pairwise (fun i j => x i ≠ x j) →
    ∀ μ : RieszMF.Linear.E d → ℝ, RieszMF.Global.IsProbDensity μ →
      -C * RieszMF.Global.supNorm μ ^ (s / d) * (N : ℝ) ^ (-(((d : ℝ) - s) / d)) ≤
        RieszMF.Linear.modEnergy N h x μ := by
  intro d s hd hs1 hs2 h hI hsh hIV m hm G hG
  obtain ⟨C, hC, hP⟩ := RieszMF.Global.proposition_5_12 d s hd hs1 hs2 h hI hsh hIV m hm G hG
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN x hx μ hμ
  set L := RieszMF.Global.supNorm μ with hL
  have hL0 : 0 < L := R513.supNorm_pos hμ
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hd3 : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  set η : ℝ := (L * N) ^ (-(1 / (d:ℝ))) with hη
  have hLN : 0 < L * N := mul_pos hL0 hNpos
  have hηpos : 0 < η := Real.rpow_pos_of_pos hLN _
  have key := hP N hN x hx μ hμ (fun _ => η) (fun _ => hηpos)
  -- the smeared gap is nonnegative
  have hgap : 0 ≤ RieszMF.Global.smearGapExt N h G x (fun _ => η) := by
    unfold RieszMF.Global.smearGapExt
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _
  -- evaluate the error term
  have herr : C / N * ∑ i : Fin N, (η ^ (-s) / N + L * η ^ ((d:ℝ) - s)) =
      2 * C * L ^ (s / d) * (N : ℝ) ^ (-(((d:ℝ) - s) / d)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e1 : η ^ (-s) = (L * N) ^ (s / d) := by
      rw [hη, ← Real.rpow_mul hLN.le]; congr 1; ring
    have e2 : η ^ ((d:ℝ) - s) = (L * N) ^ (-(((d:ℝ) - s) / d)) := by
      rw [hη, ← Real.rpow_mul hLN.le]; congr 1; field_simp
    rw [e1, e2, Real.mul_rpow hL0.le hNpos.le, Real.mul_rpow hL0.le hNpos.le]
    have e3 : (N:ℝ) ^ (s / d) / N = (N : ℝ) ^ (-(((d:ℝ) - s) / d)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]; congr 1; field_simp; ring
    have e4 : L * (L ^ (-(((d:ℝ) - s) / d)) * (N : ℝ) ^ (-(((d:ℝ) - s) / d))) =
        L ^ (s / d) * (N : ℝ) ^ (-(((d:ℝ) - s) / d)) := by
      rw [← mul_assoc]; congr 1
      rw [show L * L ^ (-(((d:ℝ) - s) / d)) = L ^ (1:ℝ) * L ^ (-(((d:ℝ) - s) / d)) by
        rw [Real.rpow_one], ← Real.rpow_add hL0]
      congr 1; field_simp; ring
    rw [mul_div_assoc, e3, e4]
    field_simp
    ring
  rw [herr] at key
  have : -(2 * C) * L ^ (s / d) * (N : ℝ) ^ (-(((d:ℝ) - s) / d)) =
      -(2 * C * L ^ (s / d) * (N : ℝ) ^ (-(((d:ℝ) - s) / d))) := by ring
  rw [this]
  linarith
