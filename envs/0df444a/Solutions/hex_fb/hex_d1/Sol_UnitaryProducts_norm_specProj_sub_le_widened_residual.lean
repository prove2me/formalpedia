-- Prove2me | solution 1 for UnitaryProducts.norm_specProj_sub_le_widened_residual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:14.660152+00:00
-- url     : https://prove2.me/submissions/7852d215-1ec2-4b1c-81e8-5f0e9c26746e

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_59.hex_05.Thm_UnitaryProducts_isStarProjection_specProj
public import Theorems.hex_94.hex_14.Thm_UnitaryProducts_norm_compression_sub_comm
public import Theorems.hex_50.hex_eb.Thm_UnitaryProducts_norm_one_sub_specProj_mul_specProj_le
public import Theorems.hex_96.hex_34.Thm_UnitaryProducts_norm_sub_le_max_of_isStarProjection

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical
namespace UnitaryProducts
theorem _root_.solution {A A' : 𝕄} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    {m c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hgap : HasGap hA m c δ) :
    ‖specProj hA (Metric.closedBall m c) - specProj hA' (Metric.closedBall m (c + δ / 2))‖
      ≤ 2 * max
          ‖(1 - specProj hA' (Metric.closedBall m (c + δ / 2))) * (A - A')
              * specProj hA (Metric.closedBall m c)‖
          ‖(1 - specProj hA (Metric.closedBall m c)) * (A - A')
              * specProj hA' (Metric.closedBall m (c + δ / 2))‖ / δ := by
  have hδ2 : 0 < δ / 2 := by linarith
  set M₁ := ‖(1 - specProj hA' (Metric.closedBall m (c + δ / 2))) * (A - A')
      * specProj hA (Metric.closedBall m c)‖ with hM₁
  set M₂ := ‖(1 - specProj hA (Metric.closedBall m c)) * (A - A')
      * specProj hA' (Metric.closedBall m (c + δ / 2))‖ with hM₂
  have heq : 2 * max M₁ M₂ / δ = max M₁ M₂ / (δ / 2) := by field_simp
  rw [heq]
  -- `A` within `c`, `A'` beyond `c + δ/2`
  have h₁ : ‖(1 - specProj hA' (Metric.closedBall m (c + δ / 2)))
      * specProj hA (Metric.closedBall m c)‖ ≤ M₁ / (δ / 2) :=
    norm_one_sub_specProj_mul_specProj_le (m := m) hA hA' hc hδ2
      (fun i h ↦ by simpa [Real.dist_eq] using h)
      (fun i h ↦ by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le] at h
        exact h.le)
  -- `A'` within `c + δ/2`, `A` beyond `c + δ`
  have h₂ : ‖(1 - specProj hA (Metric.closedBall m c))
      * specProj hA' (Metric.closedBall m (c + δ / 2))‖ ≤ M₂ / (δ / 2) := by
    rw [hM₂, norm_compression_sub_comm _ A A']
    exact norm_one_sub_specProj_mul_specProj_le (m := m) (c := c + δ / 2) hA' hA
      (by positivity) hδ2
      (fun i h ↦ by simpa [Real.dist_eq] using h)
      (fun i h ↦ by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le] at h
        rcases hgap i with h' | h'
        · exact absurd h' (not_le.mpr h)
        · linarith)
  exact (norm_sub_le_max_of_isStarProjection (isStarProjection_specProj hA _)
    (isStarProjection_specProj hA' _)).trans (_root_.max_le
      (h₁.trans (div_le_div_of_nonneg_right (le_max_left _ _) hδ2.le))
      (h₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) hδ2.le)))
end UnitaryProducts
