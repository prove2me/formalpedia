-- Prove2me | Theorems.hex_2c.hex_5e.Thm_SYK_GaussianChaos_mem_multiIndicesOfDegree
-- name    : SYK.GaussianChaos.mem_multiIndicesOfDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:08:59.509467+00:00
-- url     : https://prove2.me/theorems/2c5e3f3c-efe9-56a4-a437-d9e83c09afed
-- title:
--   Gaussian Chaos: mem multi Indices Of Degree
-- statement:
--   The Gaussian Chaos construction uses the mem multi Indices Of Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L260-L263
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L260-L263

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.mem_multiIndicesOfDegree {ι : Type*} [Fintype ι]
    (r : ℕ) (α : ι → ℕ) :
    α ∈ multiIndicesOfDegree r ↔ ∑ i, α i = r := by sorry
