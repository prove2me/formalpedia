-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.isForm_dbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:21:14.59371+00:00
-- url     : https://prove2.me/submissions/45452675-9965-4bc4-b123-b2ddc825eb8b

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_6e.hex_d9.Thm_GlobalTheory_L2Kaehler_pairBar_dbar
import Theorems.hex_56.hex_a2.Thm_GlobalTheory_L2Kaehler_contDiffOn_wdb
import Theorems.hex_2f.hex_af.Thm_GlobalTheory_L2Kaehler_dbar_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ca.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_dbarAt_eq
import Theorems.hex_04.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_isOpen_ovl
import Theorems.hex_dd.hex_a1.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_mem_ovl
import Theorems.hex_3e.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_trans_contDiffAt
import Theorems.hex_d6.hex_ce.Thm_ReciprocityTheory_L2DbarEstimates_Y_dbv_add
import Theorems.hex_c1.hex_7b.Thm_ReciprocityTheory_L2DbarEstimates_Y_dbv_comp
import Theorems.hex_90.hex_20.Thm_ReciprocityTheory_L2DbarEstimates_Y_dbv_holo
import Theorems.hex_7e.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_dbv_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
namespace GlobalTheory.L2Kaehler
theorem _root_.solution (A : WeightedAtlas n Y ι La) {la : La} {u : ι → Y → ℂ}
    (hu : A.IsSSec (A.kap + la) u) : IsForm A la (dbar A u) := by
  refine ⟨fun i k => (contDiffOn_wdb (A.chart i).open_target (hu.1 i) k).congr
    (dbar_symm A u i k), fun i j y hi hj ξ => ?_⟩
  set Φ := (A.chart j) ∘ (A.chart i).symm with hΦdef
  have hv0 := A.mem_ovl hi hj
  have hO : ovl A.chart i j ∈ 𝓝 (A.chart i y) := (A.isOpen_ovl i j).mem_nhds hv0
  have hΦ : DifferentiableAt ℂ Φ (A.chart i y) :=
    (A.trans_contDiffAt hi hj).differentiableAt (by norm_num)
  have hΦv : Φ (A.chart i y) = A.chart j y := by simp [Φ, (A.chart i).left_inv hi]
  set G := A.g (A.kap + la) i j ∘ (A.chart i).symm
  have hG : DifferentiableAt ℂ G (A.chart i y) := (A.holo_g _ i j).differentiableAt hO
  set β := u j ∘ (A.chart j).symm
  have hβ : DifferentiableAt ℝ β (Φ (A.chart i y)) := by
    rw [hΦv]
    exact ((hu.1 j).contDiffAt ((A.chart j).open_target.mem_nhds
      ((A.chart j).map_source hj))).differentiableAt (by simp)
  have hev : (u i ∘ (A.chart i).symm) =ᶠ[𝓝 (A.chart i y)] fun v => (β ∘ Φ) v * G v := by
    filter_upwards [hO] with v hv
    have h2 : (A.chart i).symm v ∈ (A.chart j).source := hv.2
    simp only [Function.comp, β, G, Φ, (A.chart j).left_inv h2]
    rw [hu.2 i j _ ((A.chart i).map_target hv.1) h2, mul_comm]
  rw [pairBar_dbar, pairBar_dbar, WeightedAtlas.dbarAt_eq, WeightedAtlas.dbarAt_eq, hev.fderiv_eq,
    fderiv_fun_mul (hβ.comp _ (hΦ.restrictScalars ℝ)) (hG.restrictScalars ℝ), dbv_add, dbv_smul,
    dbv_smul, dbv_holo hG, mul_zero, zero_add, dbv_comp hβ hΦ, hΦv]
  simp only [G, Function.comp, (A.chart i).left_inv hi, push, WithLp.toLp_ofLp]
  rfl
end GlobalTheory.L2Kaehler
