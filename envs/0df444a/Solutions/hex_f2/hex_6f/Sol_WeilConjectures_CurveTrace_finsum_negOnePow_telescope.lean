-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finsum_negOnePow_telescope
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.600777+00:00
-- url     : https://prove2.me/submissions/8b4595b3-e76f-4097-8a72-2e566860969c

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_negOnePow_zsmul {M : Type*} [AddCommGroup M] {f : ℤ → M}
    (hf : f.HasFiniteSupport) :
    (fun n : ℤ ↦ (n.negOnePow : ℤ) • f n).HasFiniteSupport :=
  Set.Finite.subset hf fun n hn h ↦ hn <| by
    change (n.negOnePow : ℤ) • f n = 0
    rw [h, smul_zero]

theorem _root_.solution {M : Type*} [AddCommGroup M] (u : ℤ → ℤ → M)
    (hu : (fun n ↦ u n (n + 1)).HasFiniteSupport) :
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) • (u (n - 1) n + u n (n + 1)) = 0 := by
  have h₁ := WeilConjectures.CurveTrace.hasFiniteSupport_negOnePow_zsmul hu
  have h₀ : (fun n : ℤ ↦ u (n - 1) n).HasFiniteSupport := by
    refine (Set.Finite.image (· + 1) hu).subset fun n hn ↦ ⟨n - 1, ?_, sub_add_cancel n 1⟩
    rw [Function.mem_support, sub_add_cancel]
    exact hn
  have h₂ := WeilConjectures.CurveTrace.hasFiniteSupport_negOnePow_zsmul h₀
  have hshift : ∑ᶠ n : ℤ, (n.negOnePow : ℤ) • u (n - 1) n =
      -∑ᶠ n : ℤ, (n.negOnePow : ℤ) • u n (n + 1) := by
    rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ))
      (f := fun n : ℤ ↦ (n.negOnePow : ℤ) • u (n - 1) n), ← finsum_neg_distrib]
    refine finsum_congr fun n ↦ ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, Int.negOnePow_succ, Units.val_neg, neg_smul]
  rw [finsum_congr (fun n : ℤ ↦ smul_add ((n.negOnePow : ℤ)) (u (n - 1) n) (u n (n + 1))),
    finsum_add_distrib h₂ h₁, hshift, neg_add_cancel]

section Additivity

end Additivity

end WeilConjectures.CurveTrace

end

end
