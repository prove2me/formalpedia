-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.TransferCurrentDeterminantInput.forestBlockNegativeCorrelation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:36:38.939311+00:00
-- url     : https://prove2.me/submissions/727eaeb0-ad3f-4f96-8126-72dff53eb0ca

import Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
import Definitions.hex_3c.hex_88.Def_SquareMaximality_Multigraph_TransferCurrent
import Theorems.hex_d5.hex_30.Thm_SquareMaximality_Multigraph_LabeledMultigraph_TransferCurrentDeterminantInput_kernel_posSemidef
import Theorems.hex_88.hex_14.Thm_SquareMaximality_Multigraph_HadamardFischer_principalDet_unionEdgeBlocks_le_prod
import Theorems.hex_18.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_isEdgeForest_mono
import Theorems.hex_0d.hex_38.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mem_unionEdgeBlocks
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mem_unionEdgeBlocks



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open scoped BigOperators Matrix
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]
open SquareMaximality.Multigraph.LabeledMultigraph.TransferCurrentDeterminantInput
variable {G}
namespace SquareMaximality.Multigraph.LabeledMultigraph.TransferCurrentDeterminantInput
theorem _root_.solution
    (d : G.TransferCurrentDeterminantInput) :
    G.ForestBlockNegativeCorrelation := by
  intro ι _instFintype _instNonempty F hdisj hforest
  classical
  let K : Matrix E E ℝ := d.transferFactorᴴ * d.transferFactor
  have hK : K.PosSemidef := d.kernel_posSemidef
  have hblockForest (i : ι) : G.IsEdgeForest (F i) := by
    apply G.isEdgeForest_mono hforest
    intro e he
    exact mem_unionEdgeBlocks.mpr ⟨i, he⟩
  calc
    G.containmentRatio (unionEdgeBlocks F) =
        HadamardFischer.principalDet K (unionEdgeBlocks F) :=
      d.forestPrincipalMinor (unionEdgeBlocks F) hforest
    _ ≤ ∏ i, HadamardFischer.principalDet K (F i) :=
      HadamardFischer.principalDet_unionEdgeBlocks_le_prod hK F hdisj
    _ = ∏ i, G.containmentRatio (F i) := by
      apply Finset.prod_congr rfl
      intro i _hi
      exact (d.forestPrincipalMinor (F i) (hblockForest i)).symm
end SquareMaximality.Multigraph.LabeledMultigraph.TransferCurrentDeterminantInput
