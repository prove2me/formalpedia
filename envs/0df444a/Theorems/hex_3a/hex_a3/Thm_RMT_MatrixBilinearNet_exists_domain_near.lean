-- Prove2me | Theorems.hex_3a.hex_a3.Thm_RMT_MatrixBilinearNet_exists_domain_near
-- name    : RMT.MatrixBilinearNet.exists_domain_near
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:08.109916+00:00
-- url     : https://prove2.me/theorems/3aa3c31e-b949-529c-9689-738ac9bbfe43
-- title:
--   Matrix Bilinear Net: exists domain near
-- statement:
--   The Matrix Bilinear Net construction uses the exists domain near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L527-L532
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L527-L532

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

theorem RMT.MatrixBilinearNet.exists_domain_near {m n : ℕ} {ε : ℝ}
    (N : MatrixBilinearNet m n ε) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ euclideanUnitSphere n) :
    ∃ x₀ ∈ N.domainNet, ‖x - x₀‖ ≤ ε := by sorry
