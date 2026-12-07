-- Prove2me | solution 1 for NieYangPareto.momentCone_interior_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:52:53.533804+00:00
-- url     : https://prove2.me/submissions/7335b048-ed42-4adc-9a85-c236dae08d4c

import Mathlib
import Definitions.hex_7c.hex_48.Def_NieYangPareto_MOP
import Definitions.hex_e2.hex_1c.Def_NieYangPareto_Tms
import Definitions.hex_cf.hex_e9.Def_NieYangPareto_momentCone

open MeasureTheory NieYangPareto

/-- A nonnegative combination of monomial vectors at points of `K` lies in the moment cone. -/
lemma nyp_dirac_mem {n d : ℕ} {ι : Type*} [Fintype ι] (K : Set (Fin n → ℝ))
    (g : ι → Fin n → ℝ) (hg : ∀ k, g k ∈ K) (c : ι → ℝ) (hc : ∀ k, 0 ≤ c k) :
    (∑ k, c k • monomialVector d (g k)) ∈ momentCone K d := by
  refine ⟨∑ k, ENNReal.ofReal (c k) • Measure.dirac (g k), ?_, fun α => ?_⟩
  · intro x hx
    by_contra hxK
    have hxr : x ∉ Set.range g := fun ⟨k, hk⟩ => hxK (hk ▸ hg k)
    have hcl : IsClosed (Set.range g) := (Set.finite_range g).isClosed
    rw [Measure.mem_support_iff_forall] at hx
    have := hx _ (hcl.isOpen_compl.mem_nhds hxr)
    simp [Finset.sum_apply] at this
  · have hint : ∀ k, Integrable (fun x => monomialValue x α.1)
        (ENNReal.ofReal (c k) • Measure.dirac (g k)) := fun k =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨integrable_finsetSum_measure.2 fun k _ => hint k, ?_⟩
    rw [integral_finsetSum_measure fun k _ => hint k]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialVector]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc k), smul_eq_mul]

theorem solution {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I) (d : ℕ)
    (hK : (interior P.K).Nonempty) :
    (interior (momentCone P.K d)).Nonempty := by
  obtain ⟨x0, hx0⟩ := hK
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hx0
  set δ : ℝ := ε / (d + 1) with hδdef
  have hδ : 0 < δ := by positivity
  let g : (Fin n → Fin (d + 1)) → Fin n → ℝ := fun k i => x0 i + ((k i : ℕ) : ℝ) * δ
  have hgK : ∀ k, g k ∈ P.K := fun k => interior_subset (hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    simp only [g, Real.dist_eq, add_sub_cancel_left]
    rw [abs_of_nonneg (by positivity)]
    have : ((k i : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp (k i).2
    calc ((k i : ℕ) : ℝ) * δ ≤ d * δ := by gcongr
      _ < (d + 1) * δ := by linarith
      _ = ε := by rw [hδdef]; field_simp))
  let L : ((Fin n → Fin (d + 1)) → ℝ) →ₗ[ℝ] Tms n d :=
    Fintype.linearCombination ℝ (fun k => monomialVector d (g k))
  have hL : ∀ c, L c = ∑ k, c k • monomialVector d (g k) := fun c =>
    Fintype.linearCombination_apply _ _ _
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hfmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne)
      inferInstance
    have hfg : ∀ k, f (monomialVector d (g k)) = 0 := by
      intro k
      have hmem : monomialVector d (g k) ∈ LinearMap.range L :=
        ⟨fun j => if k = j then 1 else 0, by
          rw [hL]; simp [ite_smul]⟩
      have : f (monomialVector d (g k)) ∈ (LinearMap.range L).map f := Submodule.mem_map_of_mem hmem
      rw [hfmap] at this
      simpa using this
    let cα : TmsIndex n d → ℝ := fun α => f (fun j => if α = j then 1 else 0)
    let Q : MvPolynomial (Fin n) ℝ := ∑ α : TmsIndex n d, MvPolynomial.monomial α.1 (cα α)
    have hevalQ : ∀ x, MvPolynomial.eval x Q = f (monomialVector d x) := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f]
      simp only [Q, map_sum, MvPolynomial.eval_monomial, smul_eq_mul, monomialVector,
        monomialValue]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), mul_comm]
    have hdeg : ∀ i, Q.degreeOf i ≤ d := by
      intro i
      rw [MvPolynomial.degreeOf_le_iff]
      intro β hβ
      obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hβ)
      have := MvPolynomial.support_monomial_subset hα
      rw [Finset.mem_singleton] at this
      subst this
      exact (Finsupp.le_degree i α.1).trans α.2
    let S : Fin n → Finset ℝ := fun i =>
      Finset.univ.image (fun j : Fin (d + 1) => x0 i + ((j : ℕ) : ℝ) * δ)
    have hS : ∀ i, (S i).card = d + 1 := by
      intro i
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have h' : ((a : ℕ) : ℝ) * δ = ((b : ℕ) : ℝ) * δ := by linarith [h]
        exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hδ.ne' h'))]
      simp
    have hQ : Q = 0 := by
      refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q S
        (fun i => by rw [hS]; exact Nat.lt_succ_of_le (hdeg i)) fun x hx => ?_
      have hk : ∀ i, ∃ j : Fin (d + 1), x0 i + ((j : ℕ) : ℝ) * δ = x i := fun i => by
        simpa [S] using hx i
      choose k hk using hk
      have : x = g k := funext fun i => (hk i).symm
      rw [hevalQ, this, hfg]
    have hc0 : ∀ α, cα α = 0 := by
      intro α
      have := congrArg (MvPolynomial.coeff α.1) hQ
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_zero] at this
      rw [Finset.sum_eq_single α (fun β _ hβ => if_neg fun h => hβ (Subtype.ext h))
        (by simp)] at this
      simpa using this
    apply hf0
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f]
    simp [show ∀ α, f (fun j => if α = j then 1 else 0) = 0 from hc0]
  let U : Set ((Fin n → Fin (d + 1)) → ℝ) := {c | ∀ k, 0 < c k}
  have hUo : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)
  have hsub : L '' U ⊆ momentCone P.K d := by
    rintro _ ⟨c, hc, rfl⟩
    rw [hL]
    exact nyp_dirac_mem P.K g hgK c fun k => (hc k).le
  refine ⟨L 1, interior_maximal hsub (LinearMap.isOpenMap_of_finiteDimensional L hsurj U hUo)
    ⟨1, fun _ => one_pos, rfl⟩⟩
