-- Prove2me | Theorems.hex_13.hex_e4.Thm_Auto_aux_normASum_kernel_memW0
-- name    : Auto.aux_normASum_kernel_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:08:24.290743+00:00
-- url     : https://prove2.me/theorems/13e4890c-4196-59ca-bf1e-f0338c77d6e8
-- title:
--   Auto: aux norm ASum kernel mem W0
-- statement:
--   **Lemma.**
--
--   If $\phi=\sum_j\phi_j$ in $L^2$, then
--   $\|A(\phi,\mathbf f)\|_2\le\sum_j\|A(\phi_j,\mathbf f)\|_2$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L155-L196
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L155-L196

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_normASum_kernel_memW0 {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    MemW0 (fun uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦
      ∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) := by sorry
