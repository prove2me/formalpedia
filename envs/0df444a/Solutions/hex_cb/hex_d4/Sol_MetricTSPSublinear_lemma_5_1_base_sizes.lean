-- Prove2me | solution 1 for MetricTSPSublinear.lemma_5_1_base_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:53:23.939327+00:00
-- url     : https://prove2.me/submissions/0720d920-e914-45ce-8d01-6d18862ef4d2

import Definitions.hex_f1.hex_fa.Def_MTSPR_KH1

open scoped Classical

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    {m k0 k1 : ℕ} (hk0 : 0 < k0) (hnK : n ≤ 2 ^ m) :
    ∑ t : MTSPS9.Tup m k0, ∑ s : Fin n,
        ((Finset.univ.filter (fun u => MTSPS9.IsCand d (MTSPS9.ptsOf t) s u)).card : ℝ) ≤
      2 * n * ((2 : ℝ) ^ m / k0) * ((2 : ℝ) ^ m) ^ k0 ∧
    ∑ x : MTSPS9.Tup m k0 × MTSPS9.Tup m k1,
        ((MTSPS9.H1 d (MTSPS9.ptsOf x.1) (MTSPS9.ptsOf x.2)).card : ℝ) ≤
      2 * n * k1 / k0 * (((2 : ℝ) ^ m) ^ k0 * ((2 : ℝ) ^ m) ^ k1) := by
  refine ⟨?_, MTSPS9.K_H1_sum hd hk0 hnK⟩
  calc ∑ t : MTSPS9.Tup m k0, ∑ s : Fin n,
        ((Finset.univ.filter (fun u => MTSPS9.IsCand d (MTSPS9.ptsOf t) s u)).card : ℝ)
      ≤ ∑ t : MTSPS9.Tup m k0, 2 * ∑ u, ((MTSPS9.Kball d (MTSPS9.ptsOf t) u).card : ℝ) :=
        Finset.sum_le_sum fun t _ => MTSPS9.K_sum_cand_le hd _
    _ = 2 * ∑ u, ∑ t : MTSPS9.Tup m k0, ((MTSPS9.Kball d (MTSPS9.ptsOf t) u).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _u : Fin n, ((2 : ℝ) ^ m) ^ k0 * ((2 : ℝ) ^ m / k0) := by
        gcongr with u
        exact MTSPS9.K_ball_sum hd hk0 hnK u
    _ = 2 * n * ((2 : ℝ) ^ m / k0) * ((2 : ℝ) ^ m) ^ k0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
