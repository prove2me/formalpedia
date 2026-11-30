-- Prove2me | Theorems.hex_3e.hex_7a.Thm_RMT_matrixColumnVector_eq_toEuclideanLin_single
-- name    : RMT.matrixColumnVector_eq_toEuclideanLin_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:28.986607+00:00
-- url     : https://prove2.me/theorems/3e7a9882-84f5-537f-8118-6e3c6a5412f0
-- title:
--   RMT: matrix Column Vector eq to Euclidean Lin single
-- statement:
--   The RMT construction uses the matrix Column Vector eq to Euclidean Lin single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1653-L1659
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1653-L1659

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

theorem RMT.matrixColumnVector_eq_toEuclideanLin_single {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    matrixColumnVector A j =
      A.toEuclideanLin (WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by sorry
