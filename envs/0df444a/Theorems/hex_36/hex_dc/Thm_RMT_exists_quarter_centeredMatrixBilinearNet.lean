-- Prove2me | Theorems.hex_36.hex_dc.Thm_RMT_exists_quarter_centeredMatrixBilinearNet
-- name    : RMT.exists_quarter_centeredMatrixBilinearNet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:49.754189+00:00
-- url     : https://prove2.me/theorems/36dcad35-7b4f-500b-b1ea-16bf6b421327
-- title:
--   RMT: exists quarter centered Matrix Bilinear Net
-- statement:
--   The RMT construction uses the exists quarter centered Matrix Bilinear Net property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L595-L606
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L595-L606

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

theorem RMT.exists_quarter_centeredMatrixBilinearNet (m n : ℕ) :
    ∃ N : CenteredMatrixBilinearNet m n (1 / 4),
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n))) ∧
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m))) := by sorry
