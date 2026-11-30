-- Prove2me | solution 1 for SYK.GaussianChaos.hasSum_hermiteDegreeProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:22.955134+00:00
-- url     : https://prove2.me/submissions/1a73cd47-5813-4c70-ade6-e888adececa1

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Theorems.hex_2c.hex_5e.Thm_SYK_GaussianChaos_mem_multiIndicesOfDegree
public import Theorems.hex_7f.hex_b3.Thm_SYK_GaussianChaos_hasSum_hermiteCoefficients
section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace SYK.GaussianChaos
private theorem sum_multiIndicesOfDegree {ι : Type*} [Fintype ι]
    (r : ℕ) {E : Type*} [AddCommMonoid E] (t : (ι → ℕ) → E) :
    (∑ α : {α : ι → ℕ // ∑ i, α i = r}, t α.1) =
      ∑ α ∈ multiIndicesOfDegree r, t α := by
  classical
  let e : {α : ι → ℕ // ∑ i, α i = r} ≃ (multiIndicesOfDegree r) :=
    Equiv.subtypeEquivRight fun α => (mem_multiIndicesOfDegree r α).symm
  calc
    _ = ∑ α : (multiIndicesOfDegree r), t α.1 := by
      apply Fintype.sum_equiv e
      intro α
      rfl
    _ = ∑ α ∈ multiIndicesOfDegree r, t α := by
      simpa only [Finset.univ_eq_attach] using
        (Finset.sum_attach (multiIndicesOfDegree r) (fun α => t α))
end SYK.GaussianChaos
end
end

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
    HasSum (fun r : ℕ => hermiteDegreeProjection r f) f := by
  classical
  let t : (ι → ℕ) → Lp ℝ 2 (gaussianCouplings ι) :=
    fun α => (⟪hermiteLp α, f⟫_ℝ /
      ∏ i : ι, ((α i).factorial : ℝ)) • hermiteLp α
  have hall : HasSum t f := hasSum_hermiteCoefficients hdense f
  have hgroup : HasSum (fun p : Σ r : ℕ, {α : ι → ℕ // ∑ i, α i = r} =>
      t p.2.1) f := by
    exact (multiIndexDegreeEquiv (ι := ι)).symm.hasSum_iff.mpr hall
  apply hgroup.sigma
  intro r
  simpa only [hermiteDegreeProjection, hermiteFiniteProjection,
    ← sum_multiIndicesOfDegree, t] using
    (hasSum_fintype (fun α : {α : ι → ℕ // ∑ i, α i = r} => t α.1))
end SYK.GaussianChaos
