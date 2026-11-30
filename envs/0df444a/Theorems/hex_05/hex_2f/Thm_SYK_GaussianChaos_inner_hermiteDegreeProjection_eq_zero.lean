-- Prove2me | Theorems.hex_05.hex_2f.Thm_SYK_GaussianChaos_inner_hermiteDegreeProjection_eq_zero
-- name    : SYK.GaussianChaos.inner_hermiteDegreeProjection_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:33.321061+00:00
-- url     : https://prove2.me/theorems/052f200c-9554-5c66-9582-bab04cacd147
-- title:
--   Gaussian Chaos: inner hermite Degree Projection eq zero
-- statement:
--   Distinct homogeneous Hermite chaoses are orthogonal in Gaussian L².
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L468-L490
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L468-L490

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

theorem SYK.GaussianChaos.inner_hermiteDegreeProjection_eq_zero {ι : Type*} [Fintype ι]
    (r s : ℕ) (hrs : r ≠ s)
    (f g : Lp ℝ 2 (gaussianCouplings ι)) :
    ⟪hermiteDegreeProjection r f, hermiteDegreeProjection s g⟫_ℝ = 0 := by sorry
