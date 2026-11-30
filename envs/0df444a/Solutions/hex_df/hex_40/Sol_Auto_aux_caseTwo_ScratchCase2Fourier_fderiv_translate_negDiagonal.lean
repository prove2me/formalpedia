-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.fderiv_translate_negDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:13.599199+00:00
-- url     : https://prove2.me/submissions/cdfa689b-776e-43bc-80e9-e54996f3d1b0

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (p : ℝ)
    (hF : DifferentiableAt ℝ
      (fun t : ℝ => F (w.1 - p + t, w.2 - p + t)) 0) :
    fderiv ℝ (fun q : ℝ => F (w.1 - q, w.2 - q)) p 1 =
      -aux_diagonalDerivative F (w.1 - p, w.2 - p) := by
  let z : ℝ × ℝ := (w.1 - p, w.2 - p)
  let D : ℝ → ℝ := fun t => F (z.1 + t, z.2 + t)
  have hD : HasDerivAt D (aux_diagonalDerivative F z) 0 := by
    dsimp [D, z]
    unfold aux_diagonalDerivative
    simpa using hF.hasDerivAt
  have hu : HasDerivAt (fun q : ℝ => p - q) (-1 : ℝ) p := by
    have hu0 := (hasDerivAt_const (x := p) (c := p)).sub (hasDerivAt_id p)
    have heq0 : (fun q : ℝ => p - q) =ᶠ[nhds p]
        ((fun _ : ℝ => p) - id) := by
      filter_upwards [] with q
      rfl
    have hu1 := hu0.congr_of_eventuallyEq heq0
    simpa using hu1
  have hD0 : HasDerivAt D (aux_diagonalDerivative F z) (p - p) := by
    simpa using hD
  have hcomp := hD0.comp p hu
  have hcomp' : HasDerivAt (fun q : ℝ => D (p - q))
      (aux_diagonalDerivative F z * -1) p := by
    simpa only [Function.comp_def] using hcomp
  have heq : (fun q : ℝ => F (w.1 - q, w.2 - q)) =ᶠ[nhds p]
      (fun q : ℝ => D (p - q)) := by
    filter_upwards [] with q
    dsimp [D, z]
    apply congrArg F
    ext <;> ring
  have hg := hcomp'.congr_of_eventuallyEq heq
  rw [hg.hasFDerivAt.fderiv]
  simp
  ring
end Auto.aux_caseTwo.ScratchCase2Fourier
