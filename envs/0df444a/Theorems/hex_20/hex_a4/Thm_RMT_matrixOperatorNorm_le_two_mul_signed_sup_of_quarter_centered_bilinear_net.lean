-- Prove2me | Theorems.hex_20.hex_a4.Thm_RMT_matrixOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_bilinear_net
-- name    : RMT.matrixOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_bilinear_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:55.388158+00:00
-- url     : https://prove2.me/theorems/20a4deb4-7ba2-56ea-a632-bd3f2df606b1
-- title:
--   RMT: matrix Operator Norm le two mul signed sup of quarter centered bilinear net
-- statement:
--   The RMT construction uses the matrix Operator Norm le two mul signed sup of quarter centered bilinear net property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1041-L1096
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1041-L1096

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.matrixOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_bilinear_net {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN : N.pairs.Nonempty) :
    matrixOperatorNorm A ≤
      2 * (N.signedPairs.sup'
        (hN.product ⟨true, Finset.mem_univ true⟩)
        (signedBilinearValue A)) := by sorry
