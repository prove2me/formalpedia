-- Prove2me | Theorems.hex_0b.hex_3a.Thm_RMT_hasSubgaussianMGF_inner_of_subGaussianVectorPsi2Norm_lt
-- name    : RMT.hasSubgaussianMGF_inner_of_subGaussianVectorPsi2Norm_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:16.642981+00:00
-- url     : https://prove2.me/theorems/0b3a5d81-1843-5752-be73-b280ae8445ac
-- title:
--   RMT: has Subgaussian MGF inner of sub Gaussian Vector Psi2 Norm lt
-- statement:
--   The RMT construction uses the has Subgaussian MGF inner of sub Gaussian Vector Psi2 Norm lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1363-L1375
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1363-L1375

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

theorem RMT.hasSubgaussianMGF_inner_of_subGaussianVectorPsi2Norm_lt {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianVectorPsi2Norm X μ)
    (hR : subGaussianVectorPsi2Norm X μ < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    HasSubgaussianMGF (fun ω => inner ℝ (X ω) x) ⟨R ^ 2, sq_nonneg R⟩ μ := by sorry
