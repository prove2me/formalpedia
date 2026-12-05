-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Model.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:54:57.009692+00:00
-- url     : https://prove2.me/submissions/d8b0ba7e-7c4a-4f78-8f36-21758c4efafb

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
import Theorems.hex_bd.hex_fb.Thm_GlobalTheory_Adelic_norm_pairing_le
import Theorems.hex_d0.hex_42.Thm_GlobalTheory_HilbertSamuel_Model_nrm_ofBasis_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Model
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
variable {T : ℕ} (hT : G.D + 1 ≤ T) (β J : ℝ) (hβ : 1 ≤ β)
theorem solution {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] {N m m' : ℕ}
    (b : Module.Basis (Fin m) F V) (b' : Module.Basis (Fin m') F V') (μ : (Fin N → F) →ₗ[F] V →ₗ[F] V')
    (σ : F →+* ℂ) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w f, (ofBasis b').nrm σ (μ w f) ≤ c * frameNorm A (fun k => σ (w k)) * (ofBasis b).nrm σ f := by
  refine ⟨∑ l, ∑ k, ∑ i, archSize A (Pi.single k 1) * ‖σ (b'.repr (μ (Pi.single k 1) (b i)) l)‖,
    by unfold archSize; positivity, fun w f => ?_⟩
  have hw (k) : ‖σ (w k)‖ ≤ frameNorm A (fun k => σ (w k)) * archSize A (Pi.single k 1) := by
    simpa [Pi.single_apply] using norm_pairing_le hA (fun k => σ (w k)) (Pi.single k 1)
  have hf (i) : ‖σ (b.repr f i)‖ ≤ (ofBasis b).nrm σ f := by
    rw [nrm_ofBasis_eq]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖σ (b.repr f i)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have e (l) : b'.repr (μ w f) l = ∑ k, ∑ i, w k * b.repr f i * b'.repr (μ (Pi.single k 1) (b i)) l := by
    conv_lhs => rw [pi_eq_sum_univ' w, ← b.sum_repr f]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [nrm_ofBasis_eq b']
  refine (Real.sqrt_le_iff.2 ⟨by positivity, Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩).trans ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [e, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul, map_mul, norm_mul, norm_mul]
  have := mul_le_mul_of_nonneg_right (mul_le_mul (hw k) (hf i) (norm_nonneg _) ((norm_nonneg _).trans (hw k)))
    (norm_nonneg (σ (b'.repr (μ (Pi.single k 1) (b i)) l)))
  linarith
