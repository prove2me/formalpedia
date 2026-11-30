-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxFib.setFibre_finite_of_multiHomog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:06:48.764787+00:00
-- url     : https://prove2.me/submissions/0b2d7422-fb5e-401f-a468-1e119b964dc6

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_04.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SetFibreFiniteOfGoodProj
import Theorems.hex_2b.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxFib_segre_rel
import Theorems.hex_2e.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_segre_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Pub.CxFib
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt
open ReciprocityTheory.AnForm.R (conePts)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {e : ℕ}
private lemma deg_sum_lemma_7 {V : Type} [Fintype V] (γ : V →₀ ℕ) :
    (γ.sum fun _ e => e) = Finsupp.degree γ := by
  rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype]
  intro _
  rfl
private lemma deg_single_lemma_8 {V : Type} [Fintype V] [DecidableEq V] (v : V) (n : ℕ) :
    Finsupp.degree (Finsupp.single v n) = n := by
  rw [Finsupp.degree_eq_sum]
  simp [Finsupp.single_apply]
private lemma finite_zeros_lemma_9 {V : Type} [Fintype V] [DecidableEq V] (r : V → ℕ)
    (H : V → MvPolynomial V ℂ) (hH : ∀ v, (H v).totalDegree < r v) :
    {w : V → ℂ | ∀ v, eval w (X v ^ r v - H v) = 0}.Finite := by
  classical
  set I : Ideal (MvPolynomial V ℂ) := Ideal.span (Set.range fun v => X v ^ r v - H v) with hI
  set T : Finset (V →₀ ℕ) :=
    (Fintype.piFinset fun v => Finset.range (r v)).image Finsupp.equivFunOnFinite.symm with hT
  set M : Submodule ℂ (MvPolynomial V ℂ ⧸ I) :=
    Submodule.span ℂ (↑(T.image fun α => Ideal.Quotient.mkₐ ℂ I (monomial α 1))) with hM
  have hstep : ∀ N, ∀ α : V →₀ ℕ, Finsupp.degree α = N →
      Ideal.Quotient.mkₐ ℂ I (monomial α 1) ∈ M := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro α hα
      by_cases hsmall : ∀ v, α v < r v
      · apply Submodule.subset_span
        rw [Finset.coe_image]
        refine ⟨α, ?_, rfl⟩
        rw [hT, Finset.coe_image]
        refine ⟨⇑α, ?_, ?_⟩
        · simp [Fintype.mem_piFinset, hsmall]
        · ext v
          simp
      · push Not at hsmall
        obtain ⟨v, hv⟩ := hsmall
        have hsle : Finsupp.single v (r v) ≤ α := by
          refine Finsupp.le_def.2 (fun u => ?_)
          rw [Finsupp.single_apply]
          split_ifs with h
          · subst h
            exact hv
          · exact Nat.zero_le _
        set β := α - Finsupp.single v (r v) with hβ
        have hαβ : β + Finsupp.single v (r v) = α := tsub_add_cancel_of_le hsle
        have hdeg : Finsupp.degree β + r v = N := by
          rw [← hα, ← hαβ, map_add, deg_single_lemma_8]
        have hXr : Ideal.Quotient.mkₐ ℂ I (X v ^ r v) = Ideal.Quotient.mkₐ ℂ I (H v) := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
          exact Ideal.subset_span ⟨v, rfl⟩
        rw [← hαβ, monomial_add_single, map_mul, hXr, ← map_mul, (H v).as_sum, Finset.mul_sum,
          map_sum]
        refine M.sum_mem (fun γ hγ => ?_)
        have e1 : monomial β (1 : ℂ) * monomial γ (coeff γ (H v)) =
            coeff γ (H v) • monomial (β + γ) (1 : ℂ) := by
          rw [monomial_mul, one_mul, smul_monomial, smul_eq_mul, mul_one]
        rw [e1, map_smul]
        refine M.smul_mem _ (ih _ ?_ _ rfl)
        have h1 := le_totalDegree hγ
        rw [deg_sum_lemma_7] at h1
        have h2 := hH v
        rw [map_add]
        omega
  have htop : M = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
    rw [p.as_sum, map_sum]
    refine M.sum_mem (fun α _ => ?_)
    have e1 : monomial α (coeff α p) = coeff α p • monomial α (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e1, map_smul]
    exact M.smul_mem _ (hstep _ α rfl)
  haveI : Module.Finite ℂ (MvPolynomial V ℂ ⧸ I) :=
    Module.Finite.of_fg_top ⟨T.image fun α => Ideal.Quotient.mkₐ ℂ I (monomial α 1), htop⟩
  haveI := Algebra.IsIntegral.of_finite ℂ (MvPolynomial V ℂ ⧸ I)
  have hint : ∀ v, ∃ q : Polynomial ℂ, q.Monic ∧
      Polynomial.eval₂ (algebraMap ℂ (MvPolynomial V ℂ ⧸ I)) (Ideal.Quotient.mkₐ ℂ I (X v)) q = 0 :=
    fun v => Algebra.IsIntegral.isIntegral _
  choose p hpm hp using hint
  refine (Set.Finite.pi (t := fun v => {x : ℂ | (p v).IsRoot x})
    (fun v => Polynomial.finite_setOfPred_isRoot (hpm v).ne_zero)).subset ?_
  intro w hw
  rw [Set.mem_ofPred_eq] at hw
  have hker : ∀ a ∈ I, MvPolynomial.aeval w a = 0 := by
    intro a ha
    have hle : I ≤ RingHom.ker (MvPolynomial.eval w) := by
      rw [hI, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      exact RingHom.mem_ker.mpr (hw v)
    exact RingHom.mem_ker.mp (hle ha)
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  intro v
  have hv := hp v
  rw [← Polynomial.aeval_def] at hv
  have h2 := Polynomial.aeval_algHom_apply (Ideal.Quotient.liftₐ I (MvPolynomial.aeval w) hker)
    (Ideal.Quotient.mkₐ ℂ I (X v)) (p v)
  rw [hv, map_zero] at h2
  have h3 : (Ideal.Quotient.liftₐ I (MvPolynomial.aeval w) hker) (Ideal.Quotient.mkₐ ℂ I (X v)) =
      w v := by
    simp
  rw [h3, Polynomial.coe_aeval_eq_eval] at h2
  exact h2
end GlobalTheory.CompanionTheory.Ar.Pub.CxFib
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxFib
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt
open ReciprocityTheory.AnForm.R (conePts)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Pub.CxFib
theorem _root_.solution {Q : Ideal (MRingOver ℂ ι)} (hQ : IsMultiHomogIdeal Q)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (hΨ : IsSetGoodProj (conePts Q) Ψ)
    (y : Fin e → ℂ) : (setFibre (conePts Q) Ψ y).Finite := by
  classical
  choose r hr G hGdeg hGrel using fun i => segre_rel hQ Ψ hΨ i
  have hsub : setFibre (conePts Q) Ψ y ⊆ {w | ∀ v, eval w (X v ^ r v -
      ∑ j, C ((Fin.cons 1 y : Fin (e + 1) → ℂ) j) * G v j) = 0} := by
    rintro w ⟨z, hz, rfl, hw⟩
    intro v
    rw [map_sub, map_pow, eval_X, map_sum, hGrel v z hz, hw, sub_eq_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, eval_C]
  refine (finite_zeros_lemma_9 r _ (fun v => ?_)).subset hsub
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _)
    ((Finset.sup_lt_iff (by simpa using hr v)).2 (fun j _ => ?_))
  have h1 := totalDegree_mul (C ((Fin.cons 1 y : Fin (e + 1) → ℂ) j)) (G v j)
  rw [totalDegree_C, zero_add] at h1
  have h2 := hGdeg v j
  have h3 := hr v
  omega
end GlobalTheory.CompanionTheory.Ar.Pub.CxFib
