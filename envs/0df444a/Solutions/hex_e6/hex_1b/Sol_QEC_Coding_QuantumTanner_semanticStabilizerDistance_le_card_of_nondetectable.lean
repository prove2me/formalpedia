-- Prove2me | solution 1 for QEC.Coding.QuantumTanner.semanticStabilizerDistance_le_card_of_nondetectable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T02:45:09.819752+00:00
-- url     : https://prove2.me/submissions/57287f12-f533-404f-9b1c-621561d25253

import Definitions.hex_fa.hex_bd.Def_QEC_Coding_QuantumTanner_Core
import Definitions.hex_1f.hex_a2.Def_QEC_Coding_QuantumTanner_CayleyLink
import Definitions.hex_6f.hex_e8.Def_QEC_Coding_QLDPC_AsymptoticallyGoodFamily
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_81.hex_c3.Def_QEC_Coding_CSS_Distance
import Definitions.hex_dd.hex_7d.Def_QEC_Locality_CorrectableRegions_TwoCorrectableRegionsDimension
import Definitions.hex_13.hex_f9.Def_QEC_Semantics_ErrorCorrection_FiniteMeasurementDistance
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Definitions.hex_b5.hex_21.Def_QEC_Coding_QuantumTanner_Goodness
import Theorems.hex_6d.hex_7d.Thm_QEC_Coding_QuantumTanner_semanticStabilizerDistance_detectable_of_card_lt

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.QuantumTanner
open Classical
open scoped TensorProduct
universe u v
namespace QEC.Coding.QuantumTanner
theorem _root_.solution
    {iota : Type v} [Fintype iota] [DecidableEq iota]
    (Q : StabilizerCode.SourceValidBinary iota) {distance : Nat}
    (hDistance : StabilizerCode.SemanticStabilizerDistance Q distance)
    (region : Semantics.QuditSubsystem
      (QEC.QLDPC.uniformQuditDimensions (ι := iota) 2))
    (hregion : QEC.QLDPC.SupportsNondetectableLocalOperator Q.1.code region) :
    distance ≤ Fintype.card region.SelectedCoordinates := by
  by_contra hnot
  have hcard : Fintype.card region.SelectedCoordinates < distance := by omega
  rcases hregion with ⟨localOperator, hlocal⟩
  exact hlocal
    (semanticStabilizerDistance_detectable_of_card_lt
      Q hDistance region hcard localOperator)
end QEC.Coding.QuantumTanner
