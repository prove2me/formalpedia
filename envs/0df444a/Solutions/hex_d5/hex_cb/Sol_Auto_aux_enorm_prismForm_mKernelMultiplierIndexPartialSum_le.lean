-- Prove2me | solution 1 for Auto.aux_enorm_prismForm_mKernelMultiplierIndexPartialSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:09:12.146989+00:00
-- url     : https://prove2.me/submissions/956d7938-1f1a-4460-b451-26d297978798

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_7d.hex_df.Thm_Auto_aux_prismForm_mKernelMultiplierIndexPartialSum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (hMι : ∀ ι, MemW0 (Mι ι))
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ) (N : ℕ) :
    ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n
        (mKernelMultiplierIndexPartialSum γ Mι N) (fun i => F i)‖ₑ ≤
      prismMultiplierIndexPartialAbsoluteSum γ Mι F N := by
  classical
  rw [aux_prismForm_mKernelMultiplierIndexPartialSum γ Mι hMι F N]
  unfold prismMultiplierIndexPartialAbsoluteSum
  calc
    ‖prismMultiplierIndexPartialSum γ Mι F N‖ₑ ≤
        ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
          ‖if hξ : ξ ∈ multiplierIndexSet γ then
            Auto.prismForm n γ.k γ.one_le_k γ.k_le_n
              (Mι ⟨ξ, hξ⟩) (fun i => F i)
          else 0‖ₑ := by
      exact enorm_sum_le _ _
    _ = ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
          if hξ : ξ ∈ multiplierIndexSet γ then
            ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n
              (Mι ⟨ξ, hξ⟩) (fun i => F i)‖ₑ
          else 0 := by
      apply Finset.sum_congr rfl
      intro ξ _
      split_ifs <;> simp
end Auto
