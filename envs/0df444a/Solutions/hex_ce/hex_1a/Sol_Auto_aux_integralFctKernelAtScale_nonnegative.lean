-- Prove2me | solution 1 for Auto.aux_integralFctKernelAtScale_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:57:31.463951+00:00
-- url     : https://prove2.me/submissions/af59eaa7-2078-41f7-bebc-fb86af3415e3

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_63.hex_80.Thm_Auto_aux_integralFct_triple_integrable
public import Theorems.hex_a2.hex_85.Thm_Auto_aux_integralFctKernelAtScale_eq
public import Theorems.hex_ad.hex_9a.Thm_Auto_aux_integralFct_triple_nonnegative

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution
    (psi : SchwartzMap ℝ ℝ) (s : ℝ) (hs : 0 < s)
    (f : ℝ → ℝ) (hf : aux_bounded f) :
    0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2),
      f (u 0) * f (u 1) * aux_integralFctKernelAtScale s (fun x => psi x) u := by
  rcases hf with ⟨hfmeas, hfbounded⟩
  rcases hfbounded.exists_norm_le with ⟨C, hC⟩
  have hC' : ∀ x : ℝ, |f x| ≤ C := by
    intro x
    simpa [Real.norm_eq_abs] using hC (f x) ⟨x, rfl⟩
  let μ : Measure ℝ := volume.restrict (Set.Icc 1 2)
  let A : ℝ × ℝ → ℝ := fun tx =>
    f tx.2 * aux_bf_realRescaled (s * tx.1) (fun x => psi x) tx.2
  let H : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    A (q.1, q.2.1) * A (q.1, q.2.2) * q.1⁻¹
  have hH : Integrable H (μ.prod volume) := by
    simpa [μ, H, A] using aux_integralFct_triple_integrable psi s hs f hfmeas C hC'
  have hHnonneg : 0 ≤ ∫ q : ℝ × (ℝ × ℝ), H q ∂(μ.prod volume) := by
    simpa [μ, H] using aux_integralFct_triple_nonnegative A (by simpa [μ, H] using hH)
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm.trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have heprod : MeasurePreserving (Prod.map id e) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod he
  let HE : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q =>
    A (q.1, q.2 0) * A (q.1, q.2 1) * q.1⁻¹
  have hHE_eq : HE = H ∘ Prod.map id e := by
    funext q
    dsimp [HE, H, e]
    simp [MeasurableEquiv.finTwoArrow_apply]
  have hHE : Integrable HE (μ.prod volume) := by
    rw [hHE_eq]
    exact (heprod.integrable_comp hH.aestronglyMeasurable).2 hH
  have hinner (t : ℝ) :
      (∫ u : EuclideanSpace ℝ (Fin 2), HE (t, u)) =
        ∫ xy : ℝ × ℝ, H (t, xy) := by
    change (∫ u : EuclideanSpace ℝ (Fin 2), H (t, e u)) =
      ∫ xy : ℝ × ℝ, H (t, xy)
    exact he.integral_comp e.measurableEmbedding (fun xy : ℝ × ℝ => H (t, xy))
  have hform :
      (∫ u : EuclideanSpace ℝ (Fin 2),
        f (u 0) * f (u 1) * aux_integralFctKernelAtScale s (fun x => psi x) u) =
        ∫ u : EuclideanSpace ℝ (Fin 2), ∫ t : ℝ, HE (t, u) ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with u
    rw [show aux_integralFctKernelAtScale s (fun x => psi x) u =
        ∫ t : ℝ in Set.Icc 1 2,
          aux_bf_realRescaled (s * t) (fun x => psi x) (u 0) *
            aux_bf_realRescaled (s * t) (fun x => psi x) (u 1) * t⁻¹ by
          exact aux_integralFctKernelAtScale_eq s hs.ne' _ u]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [HE, A]
    ring
  rw [hform, ← integral_integral_swap hHE]
  calc
    0 ≤ ∫ q : ℝ × (ℝ × ℝ), H q ∂(μ.prod volume) := hHnonneg
    _ = ∫ t : ℝ, ∫ xy : ℝ × ℝ, H (t, xy) ∂volume ∂μ :=
      integral_prod _ hH
    _ = ∫ t : ℝ, ∫ u : EuclideanSpace ℝ (Fin 2), HE (t, u) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (hinner t).symm
end Auto
