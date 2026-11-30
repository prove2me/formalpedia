-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_le_cfbe2f2c7e47
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:42.307551+00:00
-- url     : https://prove2.me/submissions/6b3d87a6-9795-44ba-8988-e801d8a63aaf

import Mathlib
import Definitions.hex_e4.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockMeasureChange
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_37.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockMeasureChange
import Theorems.hex_de.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_integral_le_of_le_c738a7360b98
import Theorems.hex_2f.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_nonneg_c9a1f4c26f44
import Theorems.hex_39.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockPt_mem_f2a69c99b67e
import Theorems.hex_d1.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_mem_mcPts_311f65fbc8d3
import Theorems.hex_e2.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_gram_quad_4abe9456f6b6
import Theorems.hex_9e.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_sup_real_fbab1ce3d537


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory Matrix
  SupBoundCount
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockMeasureChange
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockMeasureChange
theorem _root_.solution (d d' : HSMBlockDatum D K ι Ω) (hy : d'.y = d.y) (hk : d'.k₀ = d.k₀) (hA : d'.A = d.A) (n : ℕ)
    {r : ℕ} (f : Fin r → MRing ι) (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) {c : ℝ} (hc : 0 < c)
    (hsup : ∀ F : MRing ι, IsMultiHomog F (blockDeg d.k₀ n) → ∀ z ∈ mcPts (mCoordIdeal d.y),
      ‖eval z (map (Int.castRingHom ℂ) F)‖ / d.A.h z ^ n ≤ c * blockL2Norm d n F) (a : Fin r → ℝ) :
    a ⬝ᵥ (blockGram d' n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ a) ≤
      c ^ 2 * (a ⬝ᵥ (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ a)) := by
  have hf' : ∀ k, IsMultiHomog (f k) (blockDeg d'.k₀ n) := fun k => by rw [hk]; exact hf k
  have := d'.vol.1
  have hQ := quad_nonneg d n f hf a
  set Q := a ⬝ᵥ (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ a)
  have hpt : ∀ z ∈ mcPts (mCoordIdeal d.y), ‖comb f a z‖ ^ 2 / d.A.h z ^ (2 * n) ≤ c ^ 2 * Q := by
    intro z hz
    have h1 := sup_real d n f hf hc hsup a hz
    have h0 : 0 ≤ ‖comb f a z‖ / d.A.h z ^ n :=
      div_nonneg (norm_nonneg _) (pow_pos (d.A.pos z hz.1) n).le
    have h2 := pow_le_pow_left₀ h0 h1 2
    rwa [div_pow, ← pow_mul', mul_pow, Real.sq_sqrt hQ] at h2
  have hp : ∀ (w : ℂ) (t : ℝ), 0 ≤ ‖w‖ ^ 2 / t ^ (2 * n) := fun w t =>
    div_nonneg (sq_nonneg _) (by rw [pow_mul']; exact sq_nonneg _)
  have hmem : ∀ x, blockPt d' x ∈ mcPts (mCoordIdeal d.y) := fun x => hy ▸ blockPt_mem d' x
  rw [gram_quad d' n f hf' a, hA]
  have i1 := integral_le_of_le d'.dV (fun x => hp _ _) fun x => hpt _ (hmem x)
  have i2 := integral_le_of_le d'.dV (fun x => hp _ _) fun x => hpt _ (conjPt_mem_mcPts (hmem x))
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockMeasureChange
