-- Prove2me | solution 1 for Auto.aux_positiveTermsOutside_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:36:35.921323+00:00
-- url     : https://prove2.me/submissions/f3d46626-5433-4aae-a3c8-774302f281b2

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_a7.hex_26.Thm_Auto_aux_gammaGaussian_memW0
public import Theorems.hex_eb.hex_7d.Thm_Auto_aux_fintype_plane_product_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) : MemW0 (aux_positiveTermsOutside γ i j) := by
  let hK : γ.k - 1 + 1 = γ.k := Nat.sub_add_cancel γ.one_le_k
  let i' : Fin (γ.k - 1 + 1) := Fin.cast hK.symm i
  let g : Fin (γ.k - 1) → RealPlane → ℝ := fun r v =>
    if Fin.cast hK (i'.succAbove r) < i then
      gammaGaussian γ (Fin.cast hK (i'.succAbove r)) j v
    else gammaGaussian γ (Fin.cast hK (i'.succAbove r)) (j - 1) v
  have hg : ∀ r, MemW0 (g r) := by
    intro r
    dsimp [g]
    split_ifs
    · exact aux_gammaGaussian_memW0 γ _ j
    · exact aux_gammaGaussian_memW0 γ _ (j - 1)
  have hmain := aux_fintype_plane_product_memW0 (γ.k - 1) g hg
  simpa [aux_positiveTermsOutside, g, hK, i'] using hmain
end Auto
