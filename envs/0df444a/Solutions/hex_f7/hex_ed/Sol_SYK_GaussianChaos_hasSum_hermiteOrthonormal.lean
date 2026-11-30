-- Prove2me | solution 1 for SYK.GaussianChaos.hasSum_hermiteOrthonormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:10:18.216052+00:00
-- url     : https://prove2.me/submissions/2b17f681-4cc3-444f-a463-213ea698bc83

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
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (hdense : (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure
      = ⊤)
    (f : Lp ℝ 2 (gaussianCouplings ι)) :
    HasSum (fun α : ι → ℕ => ⟪hermiteOrthonormal α, f⟫_ℝ • hermiteOrthonormal α) f := by
  simpa only [hermiteHilbertBasis, HilbertBasis.coe_mk,
    HilbertBasis.repr_apply_apply] using (hermiteHilbertBasis hdense).hasSum_repr f
end SYK.GaussianChaos
