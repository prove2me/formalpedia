-- Prove2me | solution 1 for HitRunGaps.Spectral.theorem_1_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:03.64313+00:00
-- url     : https://prove2.me/submissions/ff5e7f97-117a-49e9-9774-71edc9c99767
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6b.hex_4d.Thm_HitRunGaps_Spectral_lemma_B_1
import Theorems.hex_14.hex_d6.Thm_HitRunGaps_Spectral_lemma_B_2
import Theorems.hex_c6.hex_f0.Thm_HitRunGaps_Spectral_lemma_B_3
import Theorems.hex_6d.hex_a1.Thm_HitRunGaps_Spectral_lemma_B_4
import Theorems.hex_d6.hex_3e.Thm_HitRunGaps_Spectral_lemma_B_5

open MeasureTheory
noncomputable section

namespace KVAux_T14
open HitRunGaps.Spectral

lemma infsup {n : ℕ} {Ω : Set (Space n)} (hΩ : IsDomain Ω) (hIP : improvedPoincare Ω < ⊤)
    (f : Q Ω) : ‖f.val‖ ^ 2 ≤ (1 + 4 * (improvedPoincare Ω).toReal) * (dualNorm f.val) ^ 2 := by
  obtain ⟨⟨u, hu, -⟩, hdn⟩ := lemma_B_2 hΩ f
  have hE := hdn u hu
  obtain ⟨hc, hg, ha⟩ := lemma_B_4 hΩ f u hu
  have hanti : ∀ i j, antiGradient u i j = -antiGradient u j i := by
    intro i j; simp only [antiGradient, neg_sub]
  have h5 := (lemma_B_5 hΩ ⟨f.val - divergence u, hc⟩ (antiGradient u) hanti hg).2 hIP
  have hB3 := lemma_B_3 hΩ u
  set a := antiEnergy (antiGradient u) with ha_def
  set P := (improvedPoincare Ω).toReal with hP
  have ha0 : 0 ≤ a := by
    rw [ha_def, antiEnergy]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hh : ‖f.val - divergence u‖ ^ 2 ≤ 4 * P * a := by
    have : ENNReal.ofReal (‖f.val - divergence u‖ ^ 2) ≤ ENNReal.ofReal (4 * P * a) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), hP,
        ENNReal.ofReal_toReal hIP.ne]
      simpa using h5
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hEu : fieldEnergy u = (dualNorm f.val) ^ 2 := by
    rw [← hE, Real.sq_sqrt]
    rw [hB3]; positivity
  have hdecomp : ‖f.val‖ ^ 2 = ‖f.val - divergence u‖ ^ 2 + 2 * a + ‖divergence u‖ ^ 2 := by
    have e : f.val = (f.val - divergence u) + divergence u := by abel
    conv_lhs => rw [e]
    rw [norm_add_sq_real, ha]
  have haE : a ≤ (dualNorm f.val) ^ 2 := by
    rw [← hEu, hB3]; nlinarith [sq_nonneg ‖divergence u‖]
  rw [hdecomp]
  have : ‖divergence u‖ ^ 2 + a = (dualNorm f.val) ^ 2 := by rw [← hEu, hB3]
  have hcs : a ≤ ‖f.val - divergence u‖ * ‖divergence u‖ := ha ▸ real_inner_le_norm _ _
  have ha2 : a ≤ 4 * P * ‖divergence u‖ ^ 2 := by
    rcases ha0.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    have h1 : a ^ 2 ≤ ‖f.val - divergence u‖ ^ 2 * ‖divergence u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ ha0 hcs 2
    have h2 : a ^ 2 ≤ 4 * P * a * ‖divergence u‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hh (by positivity))
    nlinarith
  nlinarith

end KVAux_T14

open HitRunGaps.Spectral in
theorem solution {n : ℕ} {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hconvex : Convex ℝ Ω) (hne : Ω.Nonempty) :
    babuskaAziz Ω ≤ 1 + 4 * improvedPoincare Ω := by
  have hΩ : IsDomain Ω := ⟨hopen, hbounded, ⟨hne, hconvex.isPreconnected⟩⟩
  rcases eq_or_ne (improvedPoincare Ω) ⊤ with hIP | hIP
  · rw [hIP]; simp
  have hIP' : improvedPoincare Ω < ⊤ := lt_top_iff_ne_top.2 hIP
  set C := 1 + 4 * (improvedPoincare Ω).toReal with hC
  have hCpos : 0 < C := by rw [hC]; positivity
  have hRI := (lemma_B_1 hΩ C hCpos).2 (KVAux_T14.infsup hΩ hIP')
  have hCe : ENNReal.ofReal C = 1 + 4 * improvedPoincare Ω := by
    rw [hC, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal hIP]
    simp
  rw [← hCe]
  unfold babuskaAziz
  refine iSup₂_le fun f hf => ?_
  obtain ⟨v, hv, hEv⟩ := hRI f
  refine iInf₂_le_of_le v hv ?_
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_mul hCpos.le]
  exact ENNReal.ofReal_le_ofReal hEv
