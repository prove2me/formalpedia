-- Prove2me | solution 1 for Auto.aux_reductionGamma_scales_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:52:08.448158+00:00
-- url     : https://prove2.me/submissions/a48a6ad3-0242-4fa6-a093-eb2ebebac0d7

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    (aux_reductionGamma hn D h w b hb m).scales (0 : Fin 2) =
      gaussianExpansionPair (w.bracket.scales b) m := by
  unfold aux_reductionGamma
  change Fin.lastCases (n := 1) (motive := fun _ : Fin 2 => SequencePair)
    (aux_reductionSigmaScalePair D h)
    (fun _ : Fin 1 => gaussianExpansionPair (w.bracket.scales b) m) ((0 : Fin 1).castSucc) = _
  rw [Fin.lastCases_castSucc]
end Auto
