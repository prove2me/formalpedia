-- Prove2me | solution 1 for Auto.normASumLeSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:09.328561+00:00
-- url     : https://prove2.me/submissions/edc3f5e2-d0f1-40b1-8325-10980e8ec476

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_4d.hex_71.Thm_Auto_aux_normASum_normASumLeSum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (phi : ℝ → ℝ) (phiJ : ℕ → ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (_hphi : MemLp phi 2 volume) (_hphiJ : ∀ j, MemLp (phiJ j) 2 volume)
    (_hconv : Tendsto (fun N ↦ eLpNorm
      (phi - ∑ j ∈ Finset.range N, phiJ j) 2 volume) atTop (nhds 0)) :
    eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ≤
      ∑' j, eLpNorm (twistedAverage (phiJ j) (fun i x ↦ f i x)) 2 volume := by
  exact aux_normASum_normASumLeSum hn phi phiJ f _hphi _hphiJ _hconv
end Auto
