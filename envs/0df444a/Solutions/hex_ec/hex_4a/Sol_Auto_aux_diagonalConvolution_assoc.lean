-- Prove2me | solution 1 for Auto.aux_diagonalConvolution_assoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:24:57.384204+00:00
-- url     : https://prove2.me/submissions/e0c08ba4-5319-46e3-82c2-c7dde0ffa6bd

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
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
    (F : RealPlane → ℝ) (rho sigma : ℝ → ℝ)
    (hF : MemW0 F) (hrho : MemW0 rho) (hsigma : MemW0 sigma) (v : RealPlane) :
    (∫ p : ℝ, (∫ q : ℝ, F (v.1 - p - q, v.2 - p - q) * rho q) * sigma p) =
      ∫ r : ℝ, F (v.1 - r, v.2 - r) * realConvolution rho sigma r := by
  let : Measure.IsAddHaarMeasure (volume : Measure RealPlane) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure ((RealPlane × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × (ℝ × ℝ))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let diag : RealPlane := ((1 : ℝ), (1 : ℝ))
  let shift₁ : ((RealPlane × ℝ) ≃L[ℝ] (RealPlane × ℝ)) :=
    aux_convolutionAlongShear diag
  let shift₂ : (((RealPlane × ℝ) × ℝ) ≃L[ℝ] ((RealPlane × ℝ) × ℝ)) :=
    aux_convolutionAlongShear (diag, (0 : ℝ))
  let T : (((RealPlane × ℝ) × ℝ) ≃L[ℝ] ((RealPlane × ℝ) × ℝ)) :=
    (shift₁.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans shift₂
  let P : (RealPlane × ℝ) × ℝ → ℝ := fun x => F x.1.1 * rho x.1.2 * sigma x.2
  have hP : MemW0 P := by
    simpa [P] using (hF.aux_mul_prod hrho).aux_mul_prod hsigma
  let assoc := (ContinuousLinearEquiv.prodAssoc ℝ RealPlane ℝ ℝ).symm
  let H : ℝ × ℝ → ℝ := fun qp =>
    F (v.1 - qp.1 - qp.2, v.2 - qp.1 - qp.2) * rho qp.1 * sigma qp.2
  have hH_w0 : MemW0 H := by
    have hPT : MemW0 (P ∘ T) :=
      Auto.aux_memW0_comp_continuousLinearEquiv hP T
    have hPTA : MemW0 ((P ∘ T) ∘ assoc) :=
      Auto.aux_memW0_comp_continuousLinearEquiv hPT assoc
    have hslice := hPTA.aux_memW0_slice_of_addHaar v
    convert hslice using 1
    funext qp
    rcases qp with ⟨q, p⟩
    dsimp [H, P, T, shift₁, shift₂, assoc, diag, aux_convolutionAlongShear]
    have hv : (v.1 - q - p, v.2 - q - p) =
        v - (q * (1 : ℝ), q * (1 : ℝ)) - (p * (1 : ℝ), p * (1 : ℝ)) := by
      ext <;> dsimp <;> ring
    rw [hv]
    ring_nf
  have hH : Integrable H :=
    Auto.aux_memW0_integrable_of_addHaar hH_w0
  have hLeft :
      (∫ p : ℝ, (∫ q : ℝ, F (v.1 - p - q, v.2 - p - q) * rho q) * sigma p) =
        ∫ p : ℝ, ∫ q : ℝ, H (q, p) := by
    apply integral_congr_ae
    filter_upwards [] with p
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with q
    dsimp [H]
    ring_nf
  have hH_swap : (∫ p : ℝ, ∫ q : ℝ, H (q, p)) = ∫ qp : ℝ × ℝ, H qp := by
    calc
      (∫ p : ℝ, ∫ q : ℝ, H (q, p)) = ∫ q : ℝ, ∫ p : ℝ, H (q, p) := by
        simpa only using (integral_integral_swap hH).symm
      _ = ∫ qp : ℝ × ℝ, H qp := by
        simpa only [Measure.volume_eq_prod] using (integral_prod H hH).symm
  let G : ℝ × ℝ → ℝ := fun rp =>
    F (v.1 - rp.1, v.2 - rp.1) * rho (rp.1 - rp.2) * sigma rp.2
  let shear : RealPlane ≃ᵐ RealPlane :=
    { toFun := fun rp => (rp.1 - rp.2, rp.2)
      invFun := fun qp => (qp.1 + qp.2, qp.2)
      left_inv := by
        rintro ⟨r, p⟩
        ext <;> ring
      right_inv := by
        rintro ⟨q, p⟩
        ext <;> ring
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have hShear : MeasurePreserving shear volume volume :=
    by
      change MeasurePreserving (fun rp : RealPlane => (rp.1 - rp.2, rp.2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
      exact measurePreserving_sub_prod (volume : Measure ℝ) (volume : Measure ℝ)
  have hG_eq : G = H ∘ shear := by
    funext rp
    rcases rp with ⟨r, p⟩
    dsimp [G, H, shear]
    ring_nf
  have hG : Integrable G := by
    rw [hG_eq]
    exact hShear.integrable_comp_of_integrable hH
  have hChange : (∫ qp : ℝ × ℝ, H qp) = ∫ rp : ℝ × ℝ, G rp := by
    rw [hG_eq]
    exact (hShear.integral_comp' H).symm
  have hRight :
      (∫ r : ℝ, F (v.1 - r, v.2 - r) * realConvolution rho sigma r) =
        ∫ r : ℝ, ∫ p : ℝ, G (r, p) := by
    apply integral_congr_ae
    filter_upwards [] with r
    unfold realConvolution
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with p
    dsimp [G]
    ring
  have hG_fubini : (∫ r : ℝ, ∫ p : ℝ, G (r, p)) = ∫ rp : ℝ × ℝ, G rp := by
    simpa only [Measure.volume_eq_prod] using (integral_prod G hG).symm
  calc
    (∫ p : ℝ, (∫ q : ℝ, F (v.1 - p - q, v.2 - p - q) * rho q) * sigma p) =
        ∫ p : ℝ, ∫ q : ℝ, H (q, p) := hLeft
    _ = ∫ qp : ℝ × ℝ, H qp := hH_swap
    _ = ∫ rp : ℝ × ℝ, G rp := hChange
    _ = ∫ r : ℝ, ∫ p : ℝ, G (r, p) := hG_fubini.symm
    _ = ∫ r : ℝ, F (v.1 - r, v.2 - r) * realConvolution rho sigma r := hRight.symm
end Auto
