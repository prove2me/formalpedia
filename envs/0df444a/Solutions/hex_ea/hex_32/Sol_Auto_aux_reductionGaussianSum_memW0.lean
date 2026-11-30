-- Prove2me | solution 1 for Auto.aux_reductionGaussianSum_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:54:35.12855+00:00
-- url     : https://prove2.me/submissions/78e489bb-d8cb-44c7-a8d0-5722c410ad58

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_35.hex_1e.Thm_Auto_aux_twoDimensionalGaussian_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (m : Fin 2 → ℕ) (j : ℤ) : MemW0 (aux_reductionGaussianSum D h w m j) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector 1 × RealVector 1)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure RealPlane) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hplane : MemW0 (fun v : RealPlane => ∑ b ∈ w.bracket.B,
      twoDimensionalGaussian
        (fun r => gaussianExpansionPair (w.bracket.scales b) m r j)
        (w.bracket.orientation b) v) := by
    apply aux_memW0_finset_sum
    intro b hb
    apply aux_twoDimensionalGaussian_memW0
    intro r
    exact aux_spacedSequence_pos (w.scales_in_A b hb m r) j
  have hcomp : MemW0 ((fun v : RealPlane => ∑ b ∈ w.bracket.B,
      twoDimensionalGaussian
        (fun r => gaussianExpansionPair (w.bracket.scales b) m r j)
        (w.bracket.orientation b) v) ∘ aux_reductionBasePlaneEquiv) :=
    aux_memW0_comp_continuousLinearEquiv hplane aux_reductionBasePlaneEquiv
  convert hcomp using 1
  funext x
  rfl
end Auto
