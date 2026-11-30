-- Prove2me | solution 1 for QEC.Coding.QuantumTanner.binaryEntropy_lt_iff_binEntropy_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T06:38:10.143596+00:00
-- url     : https://prove2.me/submissions/52a5bd17-79f8-4fa5-aae3-917bdf2fe8a4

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
import Theorems.hex_8a.hex_a8.Thm_QEC_Coding_QuantumTanner_binaryEntropy_eq_binEntropy_div_log_two

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.QuantumTanner
open Classical
open scoped TensorProduct
universe u v
namespace QEC.Coding.QuantumTanner
theorem _root_.solution (delta rho : ℝ) :
    binaryEntropy delta < rho ↔
      Real.binEntropy delta < rho * Real.log 2 := by
  rw [binaryEntropy_eq_binEntropy_div_log_two]
  exact div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
end QEC.Coding.QuantumTanner
