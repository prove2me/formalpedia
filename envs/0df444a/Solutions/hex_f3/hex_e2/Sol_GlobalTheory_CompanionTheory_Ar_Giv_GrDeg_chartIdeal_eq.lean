-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.chartIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:06.467692+00:00
-- url     : https://prove2.me/submissions/0607b960-e599-4a13-a76b-7b1741401c4d

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
import Theorems.hex_0a.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_fib_unfib
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_unfib_fib
import Theorems.hex_bd.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_rel_fibre
import Theorems.hex_19.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_mem_fibre_iff
import Theorems.hex_4c.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_av_ne
import Theorems.hex_10.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_aeval_cpt_fibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.unfib_fib

set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
variable {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
namespace GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
theorem _root_.solution (G : GenFibre inlV (graphIdeal P g))
    (hg : ∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P) (hP : imageZ inlV (graphIdeal P g) = P)
    (i : ∀ k, fibreIdx (Sum.elim ι ι₂) (Sum.inl : K → K ⊕ K₂) k)
    (hi : IsChart (fibreIdeal Sum.inl G) i) :
    chartIdeal (fibreIdeal Sum.inl G) i =
      RingHom.ker (aeval (cpt G fun k => (av G ⟨k, i (fb k)⟩)⁻¹) :
        MvPolynomial (FV ι ι₂) G.Φ →ₐ[G.Φ] G.Φ) := by
  set T : K₂ → G.Φ := fun k => (av G ⟨k, i (fb k)⟩)⁻¹ with hT
  have hne : ∀ k, av G ⟨k, i (fb k)⟩ ≠ 0 := by
    intro k
    apply av_ne G hP hg
    intro h0
    apply hi (fb k)
    rw [mem_fibre_iff, aeval_X]
    exact h0
  have hX : ∀ q : FV ι ι₂, X q - C (cpt G T q) ∈ chartIdeal (fibreIdeal Sum.inl G) i := by
    intro q
    rw [← fib_unfib q]
    generalize unfib q = p
    rcases p with ⟨k, j⟩
    have r : C (av G ⟨k, i (fb k)⟩) * X (fib ⟨k, j⟩) - C (av G ⟨k, j⟩) * X (fib ⟨k, i (fb k)⟩) ∈
        chartIdeal (fibreIdeal Sum.inl G) i :=
      Ideal.mem_sup_left (rel_fibre G k (i (fb k)) j)
    have s : X (fib ⟨k, i (fb k)⟩) - 1 ∈ chartIdeal (fibreIdeal Sum.inl G) i :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨fb k, rfl⟩)
    have one : (C (T k) * C (av G ⟨k, i (fb k)⟩) : MvPolynomial (FV ι ι₂) G.Φ) = 1 := by
      rw [← C_mul, hT, inv_mul_cancel₀ (hne k), C_1]
    have e : (X (fib ⟨k, j⟩) - C (cpt G T (fib ⟨k, j⟩)) : MvPolynomial (FV ι ι₂) G.Φ) =
        C (T k) * (C (av G ⟨k, i (fb k)⟩) * X (fib ⟨k, j⟩) -
            C (av G ⟨k, j⟩) * X (fib ⟨k, i (fb k)⟩)) +
          C (av G ⟨k, j⟩) * C (T k) * (X (fib ⟨k, i (fb k)⟩) - 1) := by
      have : cpt G T (fib ⟨k, j⟩) = av G ⟨k, j⟩ * T k := by simp [cpt]
      rw [this, C_mul]
      linear_combination (-X (fib (ι := ι) ⟨k, j⟩)) * one
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ r) (Ideal.mul_mem_left _ _ s)
  have hf : ∀ f : MvPolynomial (FV ι ι₂) G.Φ,
      f - C (aeval (cpt G T) f) ∈ chartIdeal (fibreIdeal Sum.inl G) i := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f₁ f₂ h₁ h₂ =>
      have : f₁ + f₂ - C (aeval (cpt G T) (f₁ + f₂)) =
          (f₁ - C (aeval (cpt G T) f₁)) + (f₂ - C (aeval (cpt G T) f₂)) := by
        rw [map_add, C_add]
        ring
      rw [this]
      exact Ideal.add_mem _ h₁ h₂
    | mul_X f q h =>
      have : f * X q - C (aeval (cpt G T) (f * X q)) =
          (f - C (aeval (cpt G T) f)) * X q +
            C (aeval (cpt G T) f) * (X q - C (cpt G T q)) := by
        rw [map_mul, aeval_X, C_mul]
        ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ (hX q))
  apply le_antisymm
  · refine sup_le (fun f h => aeval_cpt_fibre G hP T f h) (Ideal.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    rcases k with ⟨k | k₂, h⟩
    · exact (h ⟨k, rfl⟩).elim
    · have hc : cpt G T ⟨⟨Sum.inr k₂, h⟩, i ⟨Sum.inr k₂, h⟩⟩ = 1 := mul_inv_cancel₀ (hne k₂)
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one, sub_eq_zero]
      exact hc
  · intro f h
    have h0 : aeval (cpt G T) f = 0 := (RingHom.mem_ker).1 h
    have := hf f
    rwa [h0, C_0, sub_zero] at this
end GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
