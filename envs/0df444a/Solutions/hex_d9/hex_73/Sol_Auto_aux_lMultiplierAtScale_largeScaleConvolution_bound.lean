-- Prove2me | solution 1 for Auto.aux_lMultiplierAtScale_largeScaleConvolution_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:26.332117+00:00
-- url     : https://prove2.me/submissions/23dba4c1-b1eb-464e-854f-4f6edd40bc33

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_6d.hex_29.Thm_Auto_aux_standardBumpRescale_translation_integral_norm
public import Theorems.hex_d7.hex_50.Thm_Auto_aux_lMultiplierAtScale_largeScaleIntegrand_memW0
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {F : RealPlane → ℝ} (hF : MemW0 F)
    (hzero : ∀ x : ℝ, (∫ q : ℝ, F (x, q)) = 0)
    (t : ℝ) (ht : 0 < t) :
    (∫ xy : RealPlane, |∫ q : ℝ,
      F (xy.1, q) * standardBumpRescale t (xy.2 - q)|) ≤
      ∫ q : ℝ, (∫ x : ℝ, ‖F (x, q)‖) *
        (∫ z : ℝ, ‖standardBump (z - q / t) - standardBump z‖) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let φ : ℝ → ℝ := standardBumpRescale t
  let K : RealPlane × ℝ → ℝ := fun z =>
    F (z.1.1, z.2) * (φ (z.1.2 - z.2) - φ z.1.2)
  have hKmem : MemW0 K := by
    simpa [K, φ] using aux_lMultiplierAtScale_largeScaleIntegrand_memW0 hF t ht
  have hK : Integrable K :=
    Auto.aux_memW0_integrable_of_addHaar hKmem
  have hFint : Integrable F :=
    Auto.aux_memW0_integrable_of_addHaar hF
  have hφmem : MemW0 φ := by
    simpa [φ] using aux_standardBumpRescale_memW0 ht
  have hφint : Integrable φ :=
    Auto.aux_memW0_integrable_of_addHaar hφmem
  let C : RealPlane → ℝ := fun xy => ∫ q : ℝ, F (xy.1, q) * φ (xy.2 - q)
  let R : RealPlane → ℝ := fun xy => ∫ q : ℝ, ‖K (xy, q)‖
  have hC_eq (xy : RealPlane) : C xy = ∫ q : ℝ, K (xy, q) := by
    have hFslice_mem : MemW0 (fun q : ℝ => F (xy.1, q)) :=
      hF.aux_memW0_slice_of_addHaar xy.1
    have hFslice : Integrable (fun q : ℝ => F (xy.1, q)) :=
      Auto.aux_memW0_integrable_of_addHaar hFslice_mem
    have hB : Integrable (fun q : ℝ => F (xy.1, q) * φ xy.2) :=
      hFslice.mul_const _
    have hKslice : Integrable (fun q : ℝ => K (xy, q)) :=
      Auto.aux_memW0_integrable_of_addHaar
        (hKmem.aux_memW0_slice_of_addHaar xy)
    have hA : Integrable (fun q : ℝ => F (xy.1, q) * φ (xy.2 - q)) := by
      have hsum := hKslice.add hB
      refine hsum.congr ?_
      filter_upwards [] with q
      dsimp [K]
      ring
    have hBzero : (∫ q : ℝ, F (xy.1, q) * φ xy.2) = 0 := by
      rw [integral_mul_const, hzero xy.1, zero_mul]
    dsimp [C]
    calc
      (∫ q : ℝ, F (xy.1, q) * φ (xy.2 - q)) =
          (∫ q : ℝ, F (xy.1, q) * φ (xy.2 - q)) -
            ∫ q : ℝ, F (xy.1, q) * φ xy.2 := by rw [hBzero, sub_zero]
      _ = ∫ q : ℝ,
          F (xy.1, q) * φ (xy.2 - q) - F (xy.1, q) * φ xy.2 :=
            (integral_sub hA hB).symm
      _ = ∫ q : ℝ, K (xy, q) := by
            apply integral_congr_ae
            filter_upwards [] with q
            dsimp [K]
            ring
  have hC : Integrable C := by
    have hs := hK.integral_prod_left
    convert hs using 1
    funext xy
    exact hC_eq xy
  have hR : Integrable R := by
    have hs := hK.integral_norm_prod_left
    convert hs using 1
  have hpoint (xy : RealPlane) : |C xy| ≤ R xy := by
    rw [hC_eq xy, ← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have hfirst : (∫ xy : RealPlane, |C xy|) ≤ ∫ xy : RealPlane, R xy := by
    have hCnorm : Integrable (fun xy : RealPlane => |C xy|) := by
      simpa only [Real.norm_eq_abs] using hC.norm
    exact integral_mono hCnorm hR hpoint
  let Fswap : RealPlane → ℝ := fun xq => F (xq.2, xq.1)
  have hFswap : MemW0 Fswap := by
    have hs := Auto.aux_memW0_comp_continuousLinearEquiv hF
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    convert hs using 1
    funext xq
    rcases xq with ⟨x, q⟩
    rfl
  have hinner (q : ℝ) :
      (∫ xy : RealPlane, ‖K (xy, q)‖) =
        (∫ x : ℝ, ‖F (x, q)‖) *
          ∫ y : ℝ, ‖φ (y - q) - φ y‖ := by
    have hFxmem : MemW0 (fun x : ℝ => F (x, q)) := by
      have hs := hFswap.aux_memW0_slice_of_addHaar q
      convert hs using 1
    have hFx : Integrable (fun x : ℝ => ‖F (x, q)‖) :=
      (Auto.aux_memW0_integrable_of_addHaar hFxmem).norm
    have hφdiff : Integrable (fun y : ℝ => φ (y - q) - φ y) :=
      (hφint.comp_sub_right q).sub hφint
    have hφnorm : Integrable (fun y : ℝ => ‖φ (y - q) - φ y‖) := hφdiff.norm
    calc
      (∫ xy : RealPlane, ‖K (xy, q)‖) =
          ∫ xy : RealPlane, ‖F (xy.1, q)‖ * ‖φ (xy.2 - q) - φ xy.2‖ := by
            apply integral_congr_ae
            filter_upwards [] with xy
            dsimp [K]
            rw [abs_mul]
      _ = (∫ x : ℝ, ‖F (x, q)‖) * ∫ y : ℝ, ‖φ (y - q) - φ y‖ := by
            simpa only [Measure.volume_eq_prod] using
              (integral_prod_mul (fun x : ℝ => ‖F (x, q)‖)
                (fun y : ℝ => ‖φ (y - q) - φ y‖))
  change (∫ xy : RealPlane, |C xy|) ≤ _
  calc
    (∫ xy : RealPlane, |C xy|) ≤ ∫ xy : RealPlane, R xy := hfirst
    _ = ∫ q : ℝ, ∫ xy : RealPlane, ‖K (xy, q)‖ := by
      change (∫ xy : RealPlane, ∫ q : ℝ, ‖K (xy, q)‖) = _
      simpa only [Measure.volume_eq_prod] using (integral_integral_swap hK.norm)
    _ = ∫ q : ℝ, (∫ x : ℝ, ‖F (x, q)‖) *
          ∫ y : ℝ, ‖φ (y - q) - φ y‖ := by
      apply integral_congr_ae
      filter_upwards [] with q
      exact hinner q
    _ = ∫ q : ℝ, (∫ x : ℝ, ‖F (x, q)‖) *
          (∫ z : ℝ, ‖standardBump (z - q / t) - standardBump z‖) := by
      apply integral_congr_ae
      filter_upwards [] with q
      have hscale : (∫ y : ℝ, ‖φ (y - q) - φ y‖) =
          ∫ z : ℝ, ‖standardBump (z - q / t) - standardBump z‖ := by
        simpa only [φ, Real.norm_eq_abs] using
          aux_standardBumpRescale_translation_integral_norm t q ht
      rw [hscale]
end Auto
