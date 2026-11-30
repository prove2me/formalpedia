-- Prove2me | solution 1 for SYK.GaussianChaos.hermiteOrthonormal_dense_of_mvPolynomialLp_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:10:54.9012+00:00
-- url     : https://prove2.me/submissions/03c2647f-be9e-4968-ac45-8636a95f395e

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Mathlib.Algebra.Polynomial.Sequence
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
section
public section
namespace SYK.GaussianChaos
private theorem mvPolynomialLp_mem_hermiteSpan {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) :
    mvPolynomialLp p ∈ Submodule.span ℝ (Set.range (hermiteLp (ι := ι))) :=
  (mvPolynomial_eval_memLp_and_hermiteSpan p).choose_spec
private theorem hermiteLp_mem_hermiteOrthonormal_span {ι : Type*} [Fintype ι]
    (α : ι → ℕ) :
    hermiteLp α ∈
      Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι))) := by
  have hpos := hermiteLp_norm_pos α
  have hrepr : hermiteLp α = ‖hermiteLp α‖ • hermiteOrthonormal α := by
    simp [hermiteOrthonormal, smul_smul, hpos.ne']
  rw [hrepr]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution
    {ι : Type*} [Fintype ι]
    (hpoly : (Submodule.span ℝ (Set.range (mvPolynomialLp (ι := ι)))).topologicalClosure
      = ⊤) :
    (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure
      = ⊤ := by
  have hle : Submodule.span ℝ (Set.range (mvPolynomialLp (ι := ι))) ≤
      Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι))) := by
    have hspan : ∀ x ∈ Submodule.span ℝ (Set.range (hermiteLp (ι := ι))),
        x ∈ Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι))) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem f hf =>
          obtain ⟨α, rfl⟩ := hf
          exact hermiteLp_mem_hermiteOrthonormal_span α
      | zero => simp
      | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
      | smul a f _ hf => exact Submodule.smul_mem _ a hf
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact hspan _ (mvPolynomialLp_mem_hermiteSpan p)
  apply top_unique
  calc
    (⊤ : Submodule ℝ (MeasureTheory.Lp ℝ 2 (gaussianCouplings ι))) =
        (Submodule.span ℝ (Set.range (mvPolynomialLp (ι := ι)))).topologicalClosure :=
      hpoly.symm
    _ ≤ (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure :=
      Submodule.topologicalClosure_mono hle
end SYK.GaussianChaos
