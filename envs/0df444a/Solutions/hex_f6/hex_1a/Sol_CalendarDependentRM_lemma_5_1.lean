-- Prove2me | solution 1 for CalendarDependentRM.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T17:43:35.926486+00:00
-- url     : https://prove2.me/submissions/59a2c0ec-7bb2-41a4-9552-484f5e004f6b

import Mathlib
import Definitions.hex_88.hex_c5.Def_CalendarDependentRM_PolicyRun

open MeasureTheory ProbabilityTheory
open scoped Classical
open CalendarDependentRM

namespace Lemma51Aux

section Hoeffding

/-- Elementary Hoeffding bound for a Bernoulli variable with mean `μ ∈ [0, 1]`. -/
lemma hoeffding_bernoulli {μ t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (ht : 0 ≤ t) :
    (1 - μ) * Real.exp (-t * μ) + μ * Real.exp (t * (1 - μ)) ≤ Real.exp (t ^ 2 / 2) := by
  let A : ℝ → ℝ := fun s => (1 - μ) + μ * Real.exp s
  have hA_pos : ∀ s : ℝ, 0 < A s := fun s => by
    dsimp [A]
    by_cases h0 : μ = 0
    · rw [h0]; norm_num
    · have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm h0)
      have hexp : 0 < μ * Real.exp s := mul_pos hμpos (Real.exp_pos s)
      linarith
  let φ : ℝ → ℝ := fun s => Real.log (A s) - s * μ - s ^ 2 / 8
  let φ' : ℝ → ℝ := fun s => μ * Real.exp s / A s - μ - s / 4
  let φ'' : ℝ → ℝ := fun s => μ * (1 - μ) * Real.exp s / (A s) ^ 2 - 1 / 4
  have hA_deriv : ∀ s : ℝ, HasDerivAt A (μ * Real.exp s) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => (1 - μ) + μ * Real.exp x) (0 + μ * Real.exp s) s :=
      (hasDerivAt_const s (1 - μ)).add ((Real.hasDerivAt_exp s).const_mul μ)
    simpa [A] using h1
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s => by
    have h1 : HasDerivAt (fun x => Real.log (A x)) (μ * Real.exp s / A s) s :=
      (hA_deriv s).log (ne_of_gt (hA_pos s))
    have h2 : HasDerivAt (fun x : ℝ => x * μ) μ s := by
      simpa using (hasDerivAt_id s).mul_const μ
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (s / 4) s := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by simp)
      exact (hp.div_const 8).congr_deriv (by ring)
    exact (h1.sub h2).sub h3
  have hφ'_deriv : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := fun s => by
    have hnum : HasDerivAt (fun x => μ * Real.exp x) (μ * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul μ
    have hdiv : HasDerivAt (fun x => μ * Real.exp x / A x)
        ((μ * Real.exp s * A s - μ * Real.exp s * (μ * Real.exp s)) / (A s) ^ 2) s :=
      hnum.div (hA_deriv s) (ne_of_gt (hA_pos s))
    have hsimp : (μ * Real.exp s * A s - μ * Real.exp s * (μ * Real.exp s)) / (A s) ^ 2 =
        μ * (1 - μ) * Real.exp s / (A s) ^ 2 := by
      dsimp [A]; ring
    rw [hsimp] at hdiv
    have hsub1 : HasDerivAt (fun x => μ * Real.exp x / A x - μ)
        (μ * (1 - μ) * Real.exp s / (A s) ^ 2) s :=
      (hdiv.sub (hasDerivAt_const s μ)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) s := by
      simpa using (hasDerivAt_id s).div_const 4
    exact hsub1.sub hlin
  have hφ''_nonpos : ∀ s : ℝ, φ'' s ≤ 0 := fun s => by
    dsimp [φ'']
    have hsq : 0 < (A s) ^ 2 := sq_pos_of_pos (hA_pos s)
    have h4 : 4 * (μ * (1 - μ) * Real.exp s) ≤ (A s) ^ 2 := by
      dsimp [A]
      nlinarith [sq_nonneg ((1 - μ) - μ * Real.exp s)]
    rw [sub_nonpos, div_le_div_iff₀ hsq (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hφ'_anti : Antitone φ' :=
    antitone_of_deriv_nonpos (fun s => (hφ'_deriv s).differentiableAt)
      (fun s => by rw [(hφ'_deriv s).deriv]; exact hφ''_nonpos s)
  have hφ'_0 : φ' 0 = 0 := by
    dsimp [φ', A]; simp
  have hφ'_nonpos : ∀ s ∈ Set.Ici (0 : ℝ), deriv φ s ≤ 0 := fun s hs => by
    rw [(hφ_deriv s).deriv]
    calc φ' s ≤ φ' 0 := hφ'_anti hs
      _ = 0 := hφ'_0
  have hφ_anti : AntitoneOn φ (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hφ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => hφ'_nonpos s (interior_subset hs))
  have hφ_0 : φ 0 = 0 := by
    dsimp [φ, A]; simp
  have hφ_le : φ t ≤ 0 := by
    calc φ t ≤ φ 0 := hφ_anti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
      _ = 0 := hφ_0
  have hlog_le : Real.log (A t) ≤ t * μ + t ^ 2 / 2 := by
    dsimp [φ] at hφ_le
    nlinarith [sq_nonneg t]
  have hexp_le : A t ≤ Real.exp (t * μ + t ^ 2 / 2) := by
    calc A t = Real.exp (Real.log (A t)) := (Real.exp_log (hA_pos t)).symm
      _ ≤ Real.exp (t * μ + t ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le
  have hmul := mul_le_mul_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos (-t * μ)))
  calc (1 - μ) * Real.exp (-t * μ) + μ * Real.exp (t * (1 - μ))
      = A t * Real.exp (-t * μ) := by
        dsimp [A]
        rw [add_mul, mul_assoc, ← Real.exp_add]
        congr 2; ring
    _ ≤ Real.exp (t * μ + t ^ 2 / 2) * Real.exp (-t * μ) := hmul
    _ = Real.exp (t ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring

end Hoeffding

section DiscreteProbability

lemma discrete_of_fintype_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : DiscreteMeasurableSpace α :=
  ⟨fun s => s.toFinite.measurableSet⟩

lemma integral_comp_finite {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {f : Ω → α} (hf : Measurable f) (φ : α → ℝ) :
    ∫ ω, φ (f ω) ∂P = ∑ a : α, φ a * P.real {ω | f ω = a} := by
  have hpart : (Set.univ : Set Ω) = ⋃ a ∈ (Finset.univ : Finset α), {ω | f ω = a} := by
    ext ω; simp
  have hmeas : ∀ a : α, MeasurableSet {ω | f ω = a} := fun a =>
    hf (MeasurableSet.of_discrete (s := {a}))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α) : Set α)
      (fun a => {ω | f ω = a}) := fun a₁ _ a₂ _ hne =>
    Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  rw [← setIntegral_univ, hpart,
    integral_biUnion_finset Finset.univ (fun a _ => hmeas a) hdisj]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hcongr : ∫ ω in {ω | f ω = a}, φ (f ω) ∂P = ∫ _ω in {ω | f ω = a}, φ a ∂P :=
      setIntegral_congr_fun (hmeas a) fun ω hω => by simp only [Set.mem_setOf_eq] at hω; rw [hω]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  · intro a _
    have hcongr : IntegrableOn (fun ω => φ (f ω)) {ω | f ω = a} P ↔
        IntegrableOn (fun _ => φ a) {ω | f ω = a} P :=
      integrableOn_congr_fun (fun ω hω => by simp only [Set.mem_setOf_eq] at hω; rw [hω]) (hmeas a)
    rw [hcongr]
    exact integrableOn_const

lemma indepFun_integral_mul_finite {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g P) (φ : α → ℝ) (ψ : β → ℝ) :
    ∫ ω, φ (f ω) * ψ (g ω) ∂P = (∫ ω, φ (f ω) ∂P) * (∫ ω, ψ (g ω) ∂P) := by
  have hprod : ∫ ω, φ (f ω) * ψ (g ω) ∂P =
      ∑ p : α × β, (φ p.1 * ψ p.2) * P.real {ω | (f ω, g ω) = p} :=
    integral_comp_finite (hf.prodMk hg) (fun p => φ p.1 * ψ p.2)
  rw [hprod, integral_comp_finite hf φ, integral_comp_finite hg ψ, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hset : {ω | (f ω, g ω) = (a, b)} = f ⁻¹' {a} ∩ g ⁻¹' {b} := by
    ext ω; simp [Prod.ext_iff]
  have hmeas_eq : P.real {ω | (f ω, g ω) = (a, b)} =
      P.real {ω | f ω = a} * P.real {ω | g ω = b} := by
    rw [hset]
    unfold Measure.real
    rw [hind.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete,
      ENNReal.toReal_mul]
    rfl
  rw [hmeas_eq]
  ring

end DiscreteProbability

section PolicyRunHelpers

variable {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {K T : ℕ} {I : Instance R J K T} {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

abbrev Slice (J : Type*) (T : ℕ) := J × (J → Fin T → Bool)

def sliceVar (run : PolicyRun I γ x P) (s : Fin K × Fin T) (ω : Ω) : Slice J T :=
  (run.req s.1 s.2 ω, fun j q => run.will s.1 s.2 j q ω)

def Dvec (run : PolicyRun I γ x P) (ω : Ω) : Fin K → Fin T :=
  fun r => run.D r ω

def allSlices (run : PolicyRun I γ x P) (ω : Ω) : (Fin K × Fin T) → Slice J T :=
  fun s => sliceVar run s ω

lemma measurable_sliceVar (run : PolicyRun I γ x P) (s : Fin K × Fin T) :
    Measurable (sliceVar run s) :=
  (run.measurable_req s.1 s.2).prodMk
    (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun q => run.measurable_will s.1 s.2 j q)

lemma measurable_Dvec (run : PolicyRun I γ x P) : Measurable (Dvec run) :=
  measurable_pi_lambda _ fun r => run.measurable_D r

lemma measurable_allSlices (run : PolicyRun I γ x P) : Measurable (allSlices run) :=
  measurable_pi_lambda _ fun s => measurable_sliceVar run s

noncomputable def Nfun (I : Instance R J K T) (i : R) (p : Fin T) (sl : Slice J T) : ℝ :=
  if i ∈ I.A sl.1 ∧ sl.2 sl.1 p = true then 1 else 0

lemma N_eq_Nfun (run : PolicyRun I γ x P) (i : R) (ℓ : Fin K) (s p : Fin T) (ω : Ω) :
    run.N i ℓ s p ω = Nfun I i p (sliceVar run (ℓ, s) ω) := rfl

lemma measureReal_req_will (run : PolicyRun I γ x P) (hx : I.Feasible x)
    (ℓ : Fin K) (s p : Fin T) (j : J) :
    P.real ({ω | run.req ℓ s ω = j} ∩ {ω | run.will ℓ s j p ω = true}) = γ * x ℓ j s p := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  have hpre1 : {ω | run.req ℓ s ω = j} = (run.req ℓ s) ⁻¹' {j} := rfl
  have hpre2 : {ω | run.will ℓ s j p ω = true} =
      (fun ω j' q' => run.will ℓ s j' q' ω) ⁻¹' {w | w j p = true} := rfl
  rw [hpre1, hpre2]
  unfold Measure.real
  rw [(run.indep_req_will ℓ s).measure_inter_preimage_eq_mul _ _
    MeasurableSet.of_discrete MeasurableSet.of_discrete, ENNReal.toReal_mul]
  change P.real {ω | run.req ℓ s ω = j} * P.real {ω | run.will ℓ s j p ω = true} = γ * x ℓ j s p
  rw [run.law_req, run.law_will]
  by_cases hlam : I.lam ℓ s j = 0
  · have hx0 : x ℓ j s p = 0 := le_antisymm (hlam ▸ hx.le_lam ℓ j s p) (hx.nonneg ℓ j s p)
    simp [hlam, hx0]
  · field_simp [hlam]

lemma prob_N_eq_one (run : PolicyRun I γ x P) (hx : I.Feasible x)
    (i : R) (ℓ : Fin K) (s p : Fin T) :
    P.real {ω | run.N i ℓ s p ω = 1} = I.meanN γ x i ℓ s p := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  have hEq : {ω | run.N i ℓ s p ω = 1} =
      ⋃ j ∈ Finset.univ.filter (fun j : J => i ∈ I.A j),
        ({ω | run.req ℓ s ω = j} ∩ {ω | run.will ℓ s j p ω = true}) := by
    ext ω
    simp only [Set.mem_setOf_eq, PolicyRun.N, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_inter_iff]
    constructor
    · intro h
      by_cases hc : i ∈ I.A (run.req ℓ s ω) ∧ run.will ℓ s (run.req ℓ s ω) p ω = true
      · exact ⟨run.req ℓ s ω, hc.1, rfl, hc.2⟩
      · simp [hc] at h
    · rintro ⟨j, hj, hreq, hwill⟩
      rw [hreq, if_pos ⟨hj, hwill⟩]
  rw [hEq, measureReal_biUnion_finset]
  · unfold Instance.meanN Instance.a
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i ∈ I.A j
    · simp [hj, measureReal_req_will run hx ℓ s p j]
    · simp [hj]
  · intro j₁ _ j₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.1.symm.trans h2.1)
  · intro j _
    exact (run.measurable_req ℓ s (MeasurableSet.of_discrete (s := {j}))).inter
      (run.measurable_will ℓ s j p (MeasurableSet.of_discrete (s := {true})))

lemma integral_exp_N_sub_mean (run : PolicyRun I γ x P) (hx : I.Feasible x)
    (i : R) (ℓ : Fin K) (s p : Fin T) {lamb : ℝ} (hl : 0 ≤ lamb) :
    ∫ ω, Real.exp (lamb * (run.N i ℓ s p ω - I.meanN γ x i ℓ s p)) ∂P ≤
      Real.exp (lamb ^ 2 / 2) := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  set μ := I.meanN γ x i ℓ s p
  let E1 : Set Ω := {ω | run.N i ℓ s p ω = 1}
  have hE1_meas : MeasurableSet E1 := by
    have : E1 = (sliceVar run (ℓ, s)) ⁻¹' {sl | Nfun I i p sl = 1} := rfl
    rw [this]
    exact measurable_sliceVar run (ℓ, s) MeasurableSet.of_discrete
  have hN_val : ∀ ω, run.N i ℓ s p ω = 1 ∨ run.N i ℓ s p ω = 0 := fun ω => by
    unfold PolicyRun.N; split_ifs <;> simp
  have hfn : ∀ ω, Real.exp (lamb * (run.N i ℓ s p ω - μ)) =
      E1.indicator (fun _ => Real.exp (lamb * (1 - μ))) ω +
      E1ᶜ.indicator (fun _ => Real.exp (-lamb * μ)) ω := fun ω => by
    by_cases h : ω ∈ E1
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), add_zero]
      simp only [E1, Set.mem_setOf_eq] at h
      rw [h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem h, zero_add]
      have h0 : run.N i ℓ s p ω = 0 := (hN_val ω).resolve_left h
      rw [h0]
      congr 1; ring
  simp_rw [hfn]
  rw [integral_add ((integrable_const _).indicator hE1_meas)
        ((integrable_const _).indicator hE1_meas.compl),
      integral_indicator_const _ hE1_meas, integral_indicator_const _ hE1_meas.compl,
      smul_eq_mul, smul_eq_mul]
  have hP1 : P.real E1 = μ := prob_N_eq_one run hx i ℓ s p
  have hP0 : P.real E1ᶜ = 1 - μ := by
    rw [probReal_compl_eq_one_sub hE1_meas, hP1]
  have hμ0 : 0 ≤ μ := by
    rw [← hP1]; exact measureReal_nonneg
  have hμ1 : μ ≤ 1 := by
    rw [← hP1]
    calc P.real E1 ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  rw [hP1, hP0, add_comm]
  exact hoeffding_bernoulli hμ0 hμ1 hl

/-- Factorization of the expectation of a product of functions of independent slices. -/
lemma integral_prod_slices (run : PolicyRun I γ x P)
    (S : Finset (Fin K × Fin T)) (g : Fin K × Fin T → Slice J T → ℝ) :
    ∫ ω, ∏ u ∈ S, g u (sliceVar run u ω) ∂P =
      ∏ u ∈ S, ∫ ω, g u (sliceVar run u ω) ∂P := by
  have : DiscreteMeasurableSpace J := discrete_of_fintype_singleton
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisj : Disjoint ({a} : Finset (Fin K × Fin T)) S := by simp [ha]
    have hind_raw := run.indep_slices.indepFun_finset {a} S hdisj
      (fun u => measurable_sliceVar run u)
    let f₁ : ({u : Fin K × Fin T // u ∈ ({a} : Finset _)} → Slice J T) → Slice J T :=
      fun h => h ⟨a, Finset.mem_singleton_self a⟩
    let f₂ : ({u : Fin K × Fin T // u ∈ S} → Slice J T) → ({u : Fin K × Fin T // u ∈ S} → Slice J T) :=
      id
    have hind : IndepFun (sliceVar run a) (fun ω (u : {u // u ∈ S}) => sliceVar run u.1 ω) P := by
      have h := hind_raw.comp (measurable_of_finite f₁) (measurable_of_finite f₂)
      exact h
    have hmeas1 : Measurable (sliceVar run a) := measurable_sliceVar run a
    have hmeas2 : Measurable (fun ω (u : {u // u ∈ S}) => sliceVar run u.1 ω) :=
      measurable_pi_lambda _ fun u => measurable_sliceVar run u.1
    let ψ : ({u : Fin K × Fin T // u ∈ S} → Slice J T) → ℝ :=
      fun h => ∏ u : {u // u ∈ S}, g u.1 (h u)
    have hprod_eq : ∀ ω, ∏ u ∈ S, g u (sliceVar run u ω) =
        ψ (fun u : {u // u ∈ S} => sliceVar run u.1 ω) := fun ω => by
      dsimp [ψ]
      exact (Finset.prod_coe_sort S (fun u => g u (sliceVar run u ω))).symm
    simp_rw [hprod_eq]
    rw [indepFun_integral_mul_finite hmeas1 hmeas2 hind (g a) ψ]
    simp_rw [← hprod_eq]
    rw [ih]

noncomputable def Vdet (I : Instance R J K T) (γ : ℝ) (x : Fin K → J → Fin T → Fin T → ℝ)
    (i : R) (m : ℕ) (d : Fin K → Fin T) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < m), ∑ s : Fin T, ∑ p : Fin T,
    if I.chain.reach ℓ s p d then I.meanN γ x i ℓ s p else 0

noncomputable def Ufun (I : Instance R J K T) (i : R) (m : ℕ) (d : Fin K → Fin T)
    (sl : (Fin K × Fin T) → Slice J T) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < m), ∑ s : Fin T, ∑ p : Fin T,
    if I.chain.reach ℓ s p d then Nfun I i p (sl (ℓ, s)) else 0

lemma exp_mgf_gap_fixed_path (run : PolicyRun I γ x P) (hx : I.Feasible x)
    {ε : ℝ} (hε : 0 < ε) (hT : (T : ℝ) * ε ≤ 1)
    (k : Fin K) (i : R) (d : Fin K → Fin T) {lamb : ℝ} (hl : 0 ≤ lamb) :
    ∫ ω, Real.exp (lamb * Ufun I i ((k : ℕ) + 1) d (allSlices run ω)) ∂P ≤
      Real.exp ((1 / (2 * ε)) * (((k : ℕ) : ℝ) + 1) * lamb ^ 2) *
        Real.exp (lamb * Vdet I γ x i ((k : ℕ) + 1) d) := by
  let S_stages : Finset (Fin K) := Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ) + 1)
  let S : Finset (Fin K × Fin T) := S_stages ×ˢ (Finset.univ : Finset (Fin T))
  let g : Fin K × Fin T → Slice J T → ℝ := fun u sl =>
    Real.exp (lamb * ∑ p : Fin T,
      if I.chain.reach u.1 u.2 p d then Nfun I i p sl - I.meanN γ x i u.1 u.2 p else 0)
  have hdiff : ∀ ω, Real.exp (lamb * Ufun I i ((k : ℕ) + 1) d (allSlices run ω)) =
      Real.exp (lamb * Vdet I γ x i ((k : ℕ) + 1) d) *
        ∏ u ∈ S, g u (sliceVar run u ω) := fun ω => by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    dsimp [g, S, Ufun, Vdet, S_stages, allSlices]
    rw [Finset.sum_product]
    have hsplit : ∀ ℓ ∈ S_stages, ∀ s : Fin T,
        (∑ p : Fin T, if I.chain.reach ℓ s p d then
            Nfun I i p (sliceVar run (ℓ, s) ω) - I.meanN γ x i ℓ s p else 0) =
        (∑ p : Fin T, if I.chain.reach ℓ s p d then Nfun I i p (sliceVar run (ℓ, s) ω) else 0) -
        (∑ p : Fin T, if I.chain.reach ℓ s p d then I.meanN γ x i ℓ s p else 0) := by
      intro ℓ _ s
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    have hsum_eq :
        ∑ ℓ ∈ S_stages, ∑ s : Fin T,
          (lamb * ∑ p : Fin T, if I.chain.reach ℓ s p d then
            Nfun I i p (sliceVar run (ℓ, s) ω) - I.meanN γ x i ℓ s p else 0) =
        lamb * ((∑ ℓ ∈ S_stages, ∑ s : Fin T, ∑ p : Fin T,
          if I.chain.reach ℓ s p d then Nfun I i p (sliceVar run (ℓ, s) ω) else 0) -
        (∑ ℓ ∈ S_stages, ∑ s : Fin T, ∑ p : Fin T,
          if I.chain.reach ℓ s p d then I.meanN γ x i ℓ s p else 0)) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => hsplit ℓ hℓ s
    dsimp only at hsum_eq ⊢
    linarith
  simp_rw [hdiff]
  rw [integral_const_mul, integral_prod_slices run S g, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
  have hfactor : ∀ u ∈ S, ∫ ω, g u (sliceVar run u ω) ∂P ≤ Real.exp (lamb ^ 2 / 2) := by
    intro u _
    by_cases hle : u.2 ≤ d u.1
    · have hsum_p : ∀ sl,
          (∑ p : Fin T, if I.chain.reach u.1 u.2 p d then
              Nfun I i p sl - I.meanN γ x i u.1 u.2 p else 0) =
            Nfun I i (I.chain.prev d u.1) sl - I.meanN γ x i u.1 u.2 (I.chain.prev d u.1) := by
        intro sl
        rw [Finset.sum_eq_single (I.chain.prev d u.1)]
        · rw [if_pos ⟨hle, rfl⟩]
        · intro p _ hp
          rw [if_neg (fun h => hp h.2.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hgeq : (fun ω => g u (sliceVar run u ω)) =
          fun ω => Real.exp (lamb * (run.N i u.1 u.2 (I.chain.prev d u.1) ω -
            I.meanN γ x i u.1 u.2 (I.chain.prev d u.1))) := by
        funext ω
        dsimp [g]
        rw [hsum_p, N_eq_Nfun]
      rw [hgeq]
      exact integral_exp_N_sub_mean run hx i u.1 u.2 (I.chain.prev d u.1) hl
    · have hsum_p : ∀ sl,
          (∑ p : Fin T, if I.chain.reach u.1 u.2 p d then
              Nfun I i p sl - I.meanN γ x i u.1 u.2 p else 0) = 0 := fun sl =>
        Finset.sum_eq_zero fun p _ => if_neg (fun h => hle h.1)
      have hgeq : (fun ω => g u (sliceVar run u ω)) = fun _ => (1 : ℝ) := by
        funext ω; dsimp [g]; rw [hsum_p, mul_zero, Real.exp_zero]
      rw [hgeq, integral_const, probReal_univ, one_smul]
      exact Real.one_le_exp (by positivity)
  have hprod_le : ∏ u ∈ S, ∫ ω, g u (sliceVar run u ω) ∂P ≤
      ∏ _u ∈ S, Real.exp (lamb ^ 2 / 2) := by
    refine Finset.prod_le_prod (fun u _ => integral_nonneg fun ω => le_of_lt (Real.exp_pos _))
      hfactor
  have hcard_stages : S_stages.card = (k : ℕ) + 1 := by
    have hbi : S_stages.card = (Finset.range ((k : ℕ) + 1)).card := by
      refine Finset.card_bij (fun (ℓ : Fin K) _ => (ℓ : ℕ)) ?_ ?_ ?_
      · intro ℓ hℓ
        simp only [S_stages, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        simp only [Finset.mem_range]; exact hℓ
      · intro ℓ₁ _ ℓ₂ _ heq; exact Fin.ext heq
      · intro n hn
        simp only [Finset.mem_range] at hn
        refine ⟨⟨n, by omega⟩, ?_, rfl⟩
        simp only [S_stages, Finset.mem_filter, Finset.mem_univ, true_and]; exact hn
    rw [hbi, Finset.card_range]
  have hcard_S : (S.card : ℝ) = (((k : ℕ) : ℝ) + 1) * (T : ℝ) := by
    simp only [S, Finset.card_product, hcard_stages, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  calc ∏ u ∈ S, ∫ ω, g u (sliceVar run u ω) ∂P
      ≤ ∏ _u ∈ S, Real.exp (lamb ^ 2 / 2) := hprod_le
    _ = Real.exp (S.card * (lamb ^ 2 / 2)) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp ((1 / (2 * ε)) * (((k : ℕ) : ℝ) + 1) * lamb ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hcard_S]
        have hT_le : (T : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr hT
        have h1 : (((k : ℕ) : ℝ) + 1) * (T : ℝ) * (lamb ^ 2 / 2) ≤
            (((k : ℕ) : ℝ) + 1) * (1 / ε) * (lamb ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hT_le (by positivity)
        have h2 : (((k : ℕ) : ℝ) + 1) * (1 / ε) * (lamb ^ 2 / 2) =
            (1 / (2 * ε)) * (((k : ℕ) : ℝ) + 1) * lamb ^ 2 := by
          field_simp [ne_of_gt hε]
        linarith

end PolicyRunHelpers

end Lemma51Aux

theorem solution {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {K T : ℕ} {I : Instance R J K T} {ε : ℝ} (hε : 0 < ε) (hT : (T : ℝ) * ε ≤ 1) {γ : ℝ}
    {x : Fin K → J → Fin T → Fin T → ℝ} (hx : I.Feasible x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I γ x P) (k : Fin K) (i : R) (q : Fin T) {lamb : ℝ} (hl : 0 ≤ lamb) :
    ∫ ω, Real.exp (lamb * run.U i ((k : ℕ) + 1) ω) ∂(ProbabilityTheory.cond P {ω | run.D k ω = q}) ≤
      Real.exp ((1 / (2 * ε)) * (((k : ℕ) : ℝ) + 1) * lamb ^ 2) *
        ∫ ω, Real.exp (lamb * run.V i ((k : ℕ) + 1) ω) ∂(ProbabilityTheory.cond P {ω | run.D k ω = q}) := by
  have : DiscreteMeasurableSpace J := Lemma51Aux.discrete_of_fintype_singleton
  set E : Set Ω := {ω | run.D k ω = q}
  by_cases hE0 : P E = 0
  · have hcond0 : ProbabilityTheory.cond P E = 0 := by
      simp [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hE0]
    rw [hcond0, integral_zero_measure, integral_zero_measure, mul_zero]
  have hcond : ProbabilityTheory.cond P E = (P E)⁻¹ • P.restrict E := rfl
  rw [hcond, integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, mul_comm (Real.exp _) (P E).toReal⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  -- Decompose E into paths d with d k = q
  let Dq : Finset (Fin K → Fin T) := Finset.univ.filter (fun d : Fin K → Fin T => d k = q)
  have hE_eq : E = ⋃ d ∈ Dq, {ω | Lemma51Aux.Dvec run ω = d} := by
    ext ω; simp [E, Dq, Lemma51Aux.Dvec]
  have hmeas_d : ∀ d : Fin K → Fin T, MeasurableSet {ω | Lemma51Aux.Dvec run ω = d} := fun d =>
    Lemma51Aux.measurable_Dvec run (MeasurableSet.of_discrete (s := {d}))
  have hdisj : Set.PairwiseDisjoint (↑Dq : Set (Fin K → Fin T))
      (fun d => {ω | Lemma51Aux.Dvec run ω = d}) := fun d₁ _ d₂ _ hne =>
    Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  have hU_on : ∀ d ω, Lemma51Aux.Dvec run ω = d →
      run.U i ((k : ℕ) + 1) ω = Lemma51Aux.Ufun I i ((k : ℕ) + 1) d (Lemma51Aux.allSlices run ω) := by
    intro d ω hω
    unfold PolicyRun.U Lemma51Aux.Ufun
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun p _ => ?_
    have hmem : ω ∈ run.Psi ℓ s p ↔ I.chain.reach ℓ s p d := by
      rw [← hω]; rfl
    simp [hmem, Lemma51Aux.N_eq_Nfun, Lemma51Aux.allSlices]
  have hV_on : ∀ d ω, Lemma51Aux.Dvec run ω = d →
      run.V i ((k : ℕ) + 1) ω = Lemma51Aux.Vdet I γ x i ((k : ℕ) + 1) d := by
    intro d ω hω
    unfold PolicyRun.V Lemma51Aux.Vdet
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun p _ => ?_
    have hmem : ω ∈ run.Psi ℓ s p ↔ I.chain.reach ℓ s p d := by
      rw [← hω]; rfl
    simp [hmem]
  have hint_U_d : ∀ d : Fin K → Fin T,
      IntegrableOn (fun ω => Real.exp (lamb * run.U i ((k : ℕ) + 1) ω))
        {ω | Lemma51Aux.Dvec run ω = d} P := fun d => by
    rw [integrableOn_congr_fun (fun ω hω => by rw [hU_on d ω hω]) (hmeas_d d)]
    let fU : ((Fin K × Fin T) → Lemma51Aux.Slice J T) → ℝ := fun sl =>
      Real.exp (lamb * Lemma51Aux.Ufun I i ((k : ℕ) + 1) d sl)
    let B : ℝ := ∑ sl, fU sl
    exact (Integrable.of_bound
        (((measurable_of_finite fU).comp (Lemma51Aux.measurable_allSlices run)).aestronglyMeasurable)
        B (Filter.Eventually.of_forall fun ω => by
          change ‖fU (Lemma51Aux.allSlices run ω)‖ ≤ B
          rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
          exact Finset.single_le_sum (f := fU) (fun sl _ => le_of_lt (Real.exp_pos _))
            (Finset.mem_univ (Lemma51Aux.allSlices run ω)))).integrableOn
  have hint_V_d : ∀ d : Fin K → Fin T,
      IntegrableOn (fun ω => Real.exp (lamb * run.V i ((k : ℕ) + 1) ω))
        {ω | Lemma51Aux.Dvec run ω = d} P := fun d => by
    rw [integrableOn_congr_fun (fun ω hω => by rw [hV_on d ω hω]) (hmeas_d d)]
    exact integrableOn_const
  rw [hE_eq, integral_biUnion_finset Dq (fun d _ => hmeas_d d) hdisj (fun d _ => hint_U_d d),
      integral_biUnion_finset Dq (fun d _ => hmeas_d d) hdisj (fun d _ => hint_V_d d),
      Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have hLHS : ∫ ω in {ω | Lemma51Aux.Dvec run ω = d},
        Real.exp (lamb * run.U i ((k : ℕ) + 1) ω) ∂P =
      P.real {ω | Lemma51Aux.Dvec run ω = d} *
        ∫ ω, Real.exp (lamb * Lemma51Aux.Ufun I i ((k : ℕ) + 1) d (Lemma51Aux.allSlices run ω)) ∂P := by
    rw [setIntegral_congr_fun (hmeas_d d) (fun ω hω => by rw [hU_on d ω hω])]
    rw [← integral_indicator (hmeas_d d)]
    have hind_fn : ∀ ω, ({ω' | Lemma51Aux.Dvec run ω' = d}).indicator
        (fun ω' => Real.exp (lamb * Lemma51Aux.Ufun I i ((k : ℕ) + 1) d (Lemma51Aux.allSlices run ω'))) ω =
        (if Lemma51Aux.Dvec run ω = d then (1 : ℝ) else 0) *
          Real.exp (lamb * Lemma51Aux.Ufun I i ((k : ℕ) + 1) d (Lemma51Aux.allSlices run ω)) := by
      intro ω
      by_cases h : Lemma51Aux.Dvec run ω = d
      · simp [Set.indicator_of_mem, h]
      · simp [Set.indicator_of_notMem, h]
    simp_rw [hind_fn]
    rw [Lemma51Aux.indepFun_integral_mul_finite (Lemma51Aux.measurable_Dvec run)
          (Lemma51Aux.measurable_allSlices run) run.indep_D
          (fun d' => if d' = d then (1 : ℝ) else 0)
          (fun sl => Real.exp (lamb * Lemma51Aux.Ufun I i ((k : ℕ) + 1) d sl))]
    congr 1
    rw [Lemma51Aux.integral_comp_finite (Lemma51Aux.measurable_Dvec run)
          (fun d' => if d' = d then (1 : ℝ) else 0)]
    rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'; simp [hd']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRHS : ∫ ω in {ω | Lemma51Aux.Dvec run ω = d},
        Real.exp (lamb * run.V i ((k : ℕ) + 1) ω) ∂P =
      P.real {ω | Lemma51Aux.Dvec run ω = d} *
        Real.exp (lamb * Lemma51Aux.Vdet I γ x i ((k : ℕ) + 1) d) := by
    rw [setIntegral_congr_fun (hmeas_d d) (fun ω hω => by rw [hV_on d ω hω]),
      setIntegral_const, smul_eq_mul]
  rw [hLHS, hRHS, ← mul_assoc, mul_comm (Real.exp _) (P.real _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Lemma51Aux.exp_mgf_gap_fixed_path run hx hε hT k i d hl) measureReal_nonneg
