-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.TransferCurrentDeterminantInput.kernel_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:30:52.034059+00:00
-- url     : https://prove2.me/submissions/47758584-465a-439e-99ec-488d5ff9f869

import Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
import Definitions.hex_3c.hex_88.Def_SquareMaximality_Multigraph_TransferCurrent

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
theorem _root_.solution (d : G.TransferCurrentDeterminantInput) :
    (d.transferFactorᴴ * d.transferFactor).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self d.transferFactor
end SquareMaximality.Multigraph.LabeledMultigraph.TransferCurrentDeterminantInput
