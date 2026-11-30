-- Prove2me | solution 1 for Auto.aux_multiplierIndexPartialSum_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:30.225107+00:00
-- url     : https://prove2.me/submissions/34620eec-df89-4b77-b055-3d708e9188ab

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (Xι : MultiplierIndex γ → DoubleSequence γ.k)
    (hXι : ∀ ι, MemDoubleSequence γ.k (Xι ι))
    (i : Fin γ.k) (j : ℤ) (N : ℕ) :
    MemW0 (multiplierIndexPartialSum γ Xι i j N) := by
  classical
  unfold multiplierIndexPartialSum
  have hsum : MemW0 (fun x : RealPlane => ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
      (if hξ : ξ ∈ multiplierIndexSet γ then Xι ⟨ξ, hξ⟩ i j else 0) x) := by
    apply Auto.aux_memW0_finset_sum
    intro ξ hξ
    have hmem : ξ ∈ multiplierIndexSet γ :=
      (Finset.mem_filter.mp hξ).2
    simpa [hmem] using hXι ⟨ξ, hmem⟩ i j
  convert hsum using 1
  funext x
  simp only [Finset.sum_apply]
end Auto
