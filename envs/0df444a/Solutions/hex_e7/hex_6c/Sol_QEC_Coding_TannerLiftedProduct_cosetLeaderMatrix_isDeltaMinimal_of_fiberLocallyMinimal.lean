-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.cosetLeaderMatrix_isDeltaMinimal_of_fiberLocallyMinimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T08:37:41.920205+00:00
-- url     : https://prove2.me/submissions/80e384d5-2328-4710-a527-2f1b519ab60d

import Definitions.hex_0b.hex_bd.Def_QEC_Coding_ExpanderCodes_TannerLiftedProduct
import Definitions.hex_1a.hex_08.Def_QEC_Coding_ExpanderCodes_LocallyMinimalDistance
import Definitions.hex_cf.hex_83.Def_QEC_Coding_ExpanderCodes_LocalStarExpansion
import Definitions.hex_8d.hex_d1.Def_QEC_Coding_ExpanderCodes_TannerBlockWeight
import Theorems.hex_01.hex_17.Thm_QEC_Coding_TannerLiftedProduct_faceColumn_weight_le_add_codeword_of_fiberLocallyMinimal
import Theorems.hex_c9.hex_8c.Thm_QEC_Coding_ProductExpansion_IsCosetLeader_weight_le_add_codeword
import Theorems.hex_5b.hex_6e.Thm_QEC_Coding_ProductExpansion_cosetLeaderMatrix_isCosetLeader
import Theorems.hex_c4.hex_8d.Thm_QEC_Coding_ProductExpansion_isDeltaMinimal_of_rowLeaders_and_faceColumnMinimal


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
universe u v
variable {F : Type u} {G W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Group G] [Fintype G] [DecidableEq G]
variable [Fintype W] [DecidableEq W]
variable [Fintype R] [DecidableEq R]
variable [Fintype R'] [DecidableEq R']
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (label : W → G) (h : Matrix R W F) (g' : Matrix R' W F)
    (c : Word F
      (LiftedProduct.QubitIndex (Fin 2 × R) W W (Fin 2 × R') G))
    (hcLocal : LocallyMinimalDistance.IsLocallyMinimal blockWeight
      (horizontalFiberBoundaryMoves label h g') c)
    (v : VertexIndex G) (z : Matrix W R F) (x₀ : Matrix W W F)
    (hx₀ : ∀ i, h.mulVec (ProductExpansion.row x₀ i) = z i)
    (J₃ : Finset W) (m : Nat) (beta : ℝ)
    (hJ₃ : Fintype.card W - 2 * m ≤ J₃.card)
    (hAgree : ∀ i ∈ J₃, ∀ j,
      localFaceMatrix label c v i j =
        ProductExpansion.cosetLeaderMatrix h z x₀ hx₀ i j)
    (hBudget : 4 * (m : ℝ) + 2 ≤ beta * Fintype.card W) :
    ProductExpansion.IsDeltaMinimal h
      (ProductExpansion.generatorImageParityCheck g')
      (beta * Fintype.card W)
      (ProductExpansion.cosetLeaderMatrix h z x₀ hx₀) := by
  apply ProductExpansion.isDeltaMinimal_of_rowLeaders_and_faceColumnMinimal
    h (ProductExpansion.generatorImageParityCheck g')
    (localFaceMatrix label c v)
    (ProductExpansion.cosetLeaderMatrix h z x₀ hx₀)
    J₃ m beta hJ₃ hAgree
  · intro i codeword hcodeword
    exact (ProductExpansion.cosetLeaderMatrix_isCosetLeader
      h z x₀ hx₀ i).weight_le_add_codeword codeword hcodeword
  · intro j codeword hcodeword
    exact_mod_cast
      faceColumn_weight_le_add_codeword_of_fiberLocallyMinimal
        label h g' c hcLocal v j codeword hcodeword
  · exact hBudget
end QEC.Coding.TannerLiftedProduct
