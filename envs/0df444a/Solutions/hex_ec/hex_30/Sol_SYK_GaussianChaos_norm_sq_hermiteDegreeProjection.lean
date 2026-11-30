-- Prove2me | solution 1 for SYK.GaussianChaos.norm_sq_hermiteDegreeProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:32.538132+00:00
-- url     : https://prove2.me/submissions/56beeab7-fa84-4aa5-93f4-96713138018c

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Theorems.hex_49.hex_f2.Thm_SYK_GaussianChaos_norm_sq_hermiteFiniteProjection

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (r : ℕ) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    ‖hermiteDegreeProjection r f‖ ^ 2 =
      ∑ α ∈ multiIndicesOfDegree r, |⟪hermiteLp α, f⟫_ℝ| ^ 2 /
        ∏ i : ι, ((α i).factorial : ℝ) := by
  exact norm_sq_hermiteFiniteProjection (multiIndicesOfDegree r) f
end SYK.GaussianChaos
