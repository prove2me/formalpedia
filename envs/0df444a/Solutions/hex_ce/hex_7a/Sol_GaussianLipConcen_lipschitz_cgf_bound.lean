-- Prove2me | solution 1 for GaussianLipConcen.lipschitz_cgf_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:06.60249+00:00
-- url     : https://prove2.me/submissions/a830eedf-37dd-4def-b5eb-6c2b15df38dc

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_d9.hex_27.Thm_GaussianLipConcen_cgf_mollify_tendsto_of_lipschitz
import Theorems.hex_c8.hex_c8.Thm_GaussianLipConcen_lipschitz_cgf_bound_C1
import Theorems.hex_8e.hex_fa.Thm_GaussianSobolev_mollify_lipschitzWith
import Theorems.hex_a4.hex_e2.Thm_GaussianSobolev_mollify_smooth_of_lipschitz


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hn : 0 < n) (hL : 0 < L) (hf : LipschitzWith L f) (t : ℝ) :
    let μ := stdGaussianE n
    cgf (fun x => f x - ∫ y, f y ∂μ) μ t ≤ t^2 * (L : ℝ)^2 / 2 := by
  let μ := stdGaussianE n
  have h_cgf_conv := cgf_mollify_tendsto_of_lipschitz (n := n) hf t
  have h_bound_mollify : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      cgf (fun x => mollify ε f x - ∫ y, mollify ε f y ∂μ) μ t ≤ t^2 * (L : ℝ)^2 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have h_smooth := mollify_smooth_of_lipschitz hf hε_pos
    have h_C1 : ContDiff ℝ 1 (mollify ε f) := contDiff_infty.mp h_smooth 1
    have h_lip := mollify_lipschitzWith hε_pos hf
    have h_lip' : LipschitzWith (Real.toNNReal (L : ℝ)) (mollify ε f) := by
      convert h_lip using 2
      exact Real.toNNReal_coe
    exact lipschitz_cgf_bound_C1 hn (by positivity : 0 < (L : ℝ)) h_lip' h_C1 t
  exact le_of_tendsto h_cgf_conv h_bound_mollify
end GaussianLipConcen
