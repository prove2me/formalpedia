-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.leviNonneg_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:21:47.947154+00:00
-- url     : https://prove2.me/submissions/e53fa7e1-fe9b-478d-8dad-2e7ff64afbb4

import Definitions.hex_90.hex_70.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatCalc
import Definitions.hex_b9.hex_1b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLocA
import Definitions.hex_aa.hex_12.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLoc
import Theorems.hex_c6.hex_98.Thm_ReciprocityTheory_L2DbarEstimates_Y_jz_det_ne
import Theorems.hex_2c.hex_6f.Thm_ReciprocityTheory_L2DbarEstimates_Y_levi_flat_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal Pointwise Matrix
noncomputable section
universe u
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La] (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ} {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ} (hD : A.D0 L w w0 s) (hF : A.Flat w0 s De) (φ : Y → ℝ)
    (hφ : ∀ x ∈ A.Mset w0 s De, ∃ i, x ∈ (A.chart i).source ∧
      ContDiffAt ℝ ∞ (φ ∘ (A.chart i).symm) (A.chart i x) ∧
      ∀ ξ : Fin n → ℂ, 0 ≤ A.leviAt i φ x ξ) :
    LeviNonneg n (flatStein A hD hF).z (fun y : A.Mset w0 s De => φ y) := by

  intro x ξ
  obtain ⟨i, hi, hφi, hpos⟩ := hφ x x.2
  have hdet := jz_det_ne A hD hF x x.2 i hi
  let f' : V n ≃L[ℂ] V n :=
    (LinearMap.equivOfDetNeZero (jz A w0 s i x : V n →ₗ[ℂ] V n) hdet).toContinuousLinearEquiv
  have key := levi_flat_loc A hD hF φ i x hi hφi (f'.symm (WithLp.toLp 2 ξ)).ofLp
  have h1 : jz A w0 s i x (f'.symm (WithLp.toLp 2 ξ)) = WithLp.toLp 2 ξ := f'.apply_symm_apply _
  have h2 : (fun k => jz A w0 s i x (WithLp.toLp 2 (f'.symm (WithLp.toLp 2 ξ)).ofLp) k) = ξ := by
    funext k
    rw [WithLp.toLp_ofLp, h1]
  rw [h2] at key
  rw [← key]
  exact hpos _
end ReciprocityTheory.L2DbarEstimates.Y
