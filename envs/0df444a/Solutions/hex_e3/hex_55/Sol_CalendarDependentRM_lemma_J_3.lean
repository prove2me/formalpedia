-- Prove2me | solution 1 for CalendarDependentRM.lemma_J_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T17:41:58.307168+00:00
-- url     : https://prove2.me/submissions/fdea7340-58bf-45ba-86ef-6ae07ef7d5ce

import Mathlib
import Definitions.hex_88.hex_c5.Def_CalendarDependentRM_PolicyRun
import Theorems.hex_30.hex_c8.Thm_CalendarDependentRM_lemma_J_2

open MeasureTheory ProbabilityTheory
open scoped Classical
open CalendarDependentRM

namespace LemmaJ3Aux

section DemandChainHelpers

variable {K T : ℕ} (C : DemandChain K T)

lemma pathProb_nonneg (d : Fin K → Fin T) : 0 ≤ C.pathProb d :=
  Finset.prod_nonneg fun k _ => C.trans_nonneg k _ _

lemma prob_nonneg (E : (Fin K → Fin T) → Prop) : 0 ≤ C.prob E :=
  Finset.sum_nonneg fun d _ => by split_ifs; exacts [pathProb_nonneg C d, le_rfl]

lemma prob_mono {E F : (Fin K → Fin T) → Prop} (h : ∀ d, E d → F d) :
    C.prob E ≤ C.prob F := by
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hE : E d
  · simp [hE, h d hE]
  · simp only [hE, ↓reduceIte]
    split_ifs
    · exact pathProb_nonneg C d
    · exact le_rfl

lemma condProb_nonneg (E F : (Fin K → Fin T) → Prop) : 0 ≤ C.condProb E F :=
  div_nonneg (prob_nonneg C _) (prob_nonneg C _)

lemma condProb_le_one (E F : (Fin K → Fin T) → Prop) : C.condProb E F ≤ 1 := by
  unfold DemandChain.condProb
  by_cases hF : C.prob F = 0
  · simp [hF]
  · have hpos : 0 < C.prob F := lt_of_le_of_ne (prob_nonneg C F) (Ne.symm hF)
    exact (div_le_one hpos).mpr (prob_mono C fun d hd => hd.2)

lemma sum_prob_reach_le_one (v : Fin K) (s : Fin T)
    (hsum1 : ∑ d : Fin K → Fin T, C.pathProb d = 1) :
    ∑ p : Fin T, C.prob (C.reach v s p) ≤ 1 := by
  unfold DemandChain.prob DemandChain.reach
  rw [Finset.sum_comm, ← hsum1]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.sum_eq_single (C.prev d v)]
  · split_ifs
    · exact le_rfl
    · exact pathProb_nonneg C d
  · intro p _ hp
    rw [if_neg (fun h => hp h.2.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_condProb_reach_le_one (v : Fin K) (s : Fin T) (F : (Fin K → Fin T) → Prop) :
    ∑ p : Fin T, C.condProb (C.reach v s p) F ≤ 1 := by
  unfold DemandChain.condProb
  rw [← Finset.sum_div]
  by_cases hF : C.prob F = 0
  · simp [hF]
  · have hpos : 0 < C.prob F := lt_of_le_of_ne (prob_nonneg C F) (Ne.symm hF)
    rw [div_le_one hpos]
    unfold DemandChain.prob DemandChain.reach
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.sum_eq_single (C.prev d v)]
    · by_cases hFd : F d
      · split_ifs
        · exact le_rfl
        · exact pathProb_nonneg C d
      · simp [hFd]
    · intro p _ hp
      rw [if_neg (fun h => hp h.1.2.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma prev_congr {k : Fin K} {d₁ d₂ : Fin K → Fin T}
    (h : ∀ m : Fin K, m < k → d₁ m = d₂ m) : C.prev d₁ k = C.prev d₂ k := by
  unfold DemandChain.prev
  split_ifs with h0
  · rfl
  · exact h ⟨(k : ℕ) - 1, by omega⟩ (by show (k : ℕ) - 1 < (k : ℕ); omega)

/-- Markov factorization for finite demand paths split at stage `k₀`. -/
lemma prob_split_markov (k₀ : Fin K) (q₀ : Fin T)
    {A B : (Fin K → Fin T) → Prop}
    (hA : ∀ d₁ d₂, (∀ r : Fin K, r ≤ k₀ → d₁ r = d₂ r) → (A d₁ ↔ A d₂))
    (hB : ∀ d₁ d₂, (∀ r : Fin K, k₀ < r → d₁ r = d₂ r) → (B d₁ ↔ B d₂)) :
    C.prob (fun d => A d ∧ d k₀ = q₀ ∧ B d) * C.prob (fun d => d k₀ = q₀) =
      C.prob (fun d => A d ∧ d k₀ = q₀) * C.prob (fun d => d k₀ = q₀ ∧ B d) := by
  let e := Equiv.piEquivPiSubtypeProd (fun r : Fin K => r ≤ k₀) (fun _ => Fin T)
  let Lset : Finset (Fin K) := Finset.univ.filter (fun r : Fin K => r ≤ k₀)
  let Uset : Finset (Fin K) := Finset.univ.filter (fun r : Fin K => ¬ r ≤ k₀)
  let mk (dL : {r : Fin K // r ≤ k₀} → Fin T) (dU : {r : Fin K // ¬ r ≤ k₀} → Fin T) :
      Fin K → Fin T := e.symm (dL, dU)
  let dU₀ : {r : Fin K // ¬ r ≤ k₀} → Fin T := fun _ => C.D0
  let dL₀ : {r : Fin K // r ≤ k₀} → Fin T := fun _ => q₀
  have hmkL : ∀ dL dU (r : Fin K) (hr : r ≤ k₀), mk dL dU r = dL ⟨r, hr⟩ := fun dL dU r hr => by
    simp [mk, e, Equiv.piEquivPiSubtypeProd_symm_apply, hr]
  have hmkU : ∀ dL dU (r : Fin K) (hr : ¬ r ≤ k₀), mk dL dU r = dU ⟨r, hr⟩ := fun dL dU r hr => by
    simp [mk, e, Equiv.piEquivPiSubtypeProd_symm_apply, hr]
  let PL (dL : {r : Fin K // r ≤ k₀} → Fin T) : ℝ :=
    ∏ r ∈ Lset, C.trans r (C.prev (mk dL dU₀) r) (mk dL dU₀ r)
  let PU (dU : {r : Fin K // ¬ r ≤ k₀} → Fin T) : ℝ :=
    ∏ r ∈ Uset, C.trans r (C.prev (mk dL₀ dU) r) (mk dL₀ dU r)
  have hpath : ∀ dL dU, dL ⟨k₀, le_rfl⟩ = q₀ →
      C.pathProb (mk dL dU) = PL dL * PU dU := by
    intro dL dU hk₀
    unfold DemandChain.pathProb
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin K => r ≤ k₀)]
    congr 1
    · refine Finset.prod_congr rfl fun r hr => ?_
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [hmkL dL dU r hr, hmkL dL dU₀ r hr]
      congr 1
      exact prev_congr C fun m hm => by
        have hm' : m ≤ k₀ := le_trans (le_of_lt hm) hr
        rw [hmkL dL dU m hm', hmkL dL dU₀ m hm']
    · refine Finset.prod_congr rfl fun r hr => ?_
      simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [hmkU dL dU r hr, hmkU dL₀ dU r hr]
      congr 1
      unfold DemandChain.prev
      have hr0 : (r : ℕ) ≠ 0 := by
        intro h0
        have : r ≤ k₀ := by show (r : ℕ) ≤ (k₀ : ℕ); omega
        exact hr this
      rw [dif_neg hr0, dif_neg hr0]
      set r' : Fin K := ⟨(r : ℕ) - 1, by omega⟩
      by_cases hr' : r' ≤ k₀
      · have heq : r' = k₀ := by
          apply Fin.ext
          have h1 : (k₀ : ℕ) < (r : ℕ) := not_le.mp hr
          have h2 : (r' : ℕ) ≤ (k₀ : ℕ) := hr'
          dsimp [r'] at h2 ⊢
          omega
        rw [heq, hmkL dL dU k₀ le_rfl, hmkL dL₀ dU k₀ le_rfl, hk₀]
      · rw [hmkU dL dU r' hr', hmkU dL₀ dU r' hr']
  have hfactor : ∀ (P_L : (Fin K → Fin T) → Prop) (P_U : (Fin K → Fin T) → Prop),
      (∀ d₁ d₂, (∀ r : Fin K, r ≤ k₀ → d₁ r = d₂ r) → (P_L d₁ ↔ P_L d₂)) →
      (∀ d₁ d₂, (∀ r : Fin K, k₀ < r → d₁ r = d₂ r) → (P_U d₁ ↔ P_U d₂)) →
      C.prob (fun d => P_L d ∧ d k₀ = q₀ ∧ P_U d) =
        (∑ dL, if P_L (mk dL dU₀) ∧ dL ⟨k₀, le_rfl⟩ = q₀ then PL dL else 0) *
        (∑ dU, if P_U (mk dL₀ dU) then PU dU else 0) := by
    intro P_L P_U hPL hPU
    unfold DemandChain.prob
    rw [Fintype.sum_equiv e _ (fun p =>
      if P_L (e.symm p) ∧ (e.symm p) k₀ = q₀ ∧ P_U (e.symm p) then C.pathProb (e.symm p) else 0)
      (fun d => by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun dL _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun dU _ => ?_
    change (if P_L (mk dL dU) ∧ mk dL dU k₀ = q₀ ∧ P_U (mk dL dU) then C.pathProb (mk dL dU) else 0) =
      (if P_L (mk dL dU₀) ∧ dL ⟨k₀, le_rfl⟩ = q₀ then PL dL else 0) *
      (if P_U (mk dL₀ dU) then PU dU else 0)
    have hPL_eq : P_L (mk dL dU) ↔ P_L (mk dL dU₀) :=
      hPL _ _ fun r hr => by rw [hmkL dL dU r hr, hmkL dL dU₀ r hr]
    have hPU_eq : P_U (mk dL dU) ↔ P_U (mk dL₀ dU) :=
      hPU _ _ fun r hr => by
        have hnr : ¬ r ≤ k₀ := not_le.mpr hr
        rw [hmkU dL dU r hnr, hmkU dL₀ dU r hnr]
    rw [hmkL dL dU k₀ le_rfl, hPL_eq, hPU_eq]
    by_cases h1 : P_L (mk dL dU₀) ∧ dL ⟨k₀, le_rfl⟩ = q₀
    · by_cases h2 : P_U (mk dL₀ dU)
      · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1, if_pos h2, hpath dL dU h1.2]
      · simp [h1, h2]
    · have h1' : ¬ (P_L (mk dL dU₀) ∧ dL ⟨k₀, le_rfl⟩ = q₀ ∧ P_U (mk dL₀ dU)) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, h1']
  have h1 := hfactor A B hA hB
  have h2 := hfactor (fun _ => True) (fun _ => True) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  have h3 := hfactor A (fun _ => True) hA (fun _ _ _ => Iff.rfl)
  have h4 := hfactor (fun _ => True) B (fun _ _ _ => Iff.rfl) hB
  have hEq2 : C.prob (fun d => d k₀ = q₀) = C.prob (fun d => True ∧ d k₀ = q₀ ∧ True) := by
    unfold DemandChain.prob; refine Finset.sum_congr rfl fun d _ => by simp
  have hEq3 : C.prob (fun d => A d ∧ d k₀ = q₀) = C.prob (fun d => A d ∧ d k₀ = q₀ ∧ True) := by
    unfold DemandChain.prob; refine Finset.sum_congr rfl fun d _ => by simp
  have hEq4 : C.prob (fun d => d k₀ = q₀ ∧ B d) = C.prob (fun d => True ∧ d k₀ = q₀ ∧ B d) := by
    unfold DemandChain.prob; refine Finset.sum_congr rfl fun d _ => by simp
  rw [hEq2, hEq3, hEq4, h1, h2, h3, h4]
  ring

lemma condProb_markov_eq (k₀ : Fin K) (q₀ : Fin T)
    {A B : (Fin K → Fin T) → Prop}
    (hA : ∀ d₁ d₂, (∀ r : Fin K, r ≤ k₀ → d₁ r = d₂ r) → (A d₁ ↔ A d₂))
    (hB : ∀ d₁ d₂, (∀ r : Fin K, k₀ < r → d₁ r = d₂ r) → (B d₁ ↔ B d₂))
    (hpos : 0 < C.prob (fun d => d k₀ = q₀ ∧ B d)) :
    C.condProb A (fun d => d k₀ = q₀ ∧ B d) = C.condProb A (fun d => d k₀ = q₀) := by
  have hpos0 : 0 < C.prob (fun d => d k₀ = q₀) :=
    lt_of_lt_of_le hpos (prob_mono C fun d hd => hd.1)
  unfold DemandChain.condProb
  rw [div_eq_div_iff (ne_of_gt hpos) (ne_of_gt hpos0)]
  exact prob_split_markov C k₀ q₀ hA hB

end DemandChainHelpers

section PolicyRunHelpers

variable {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {K T : ℕ} {I : Instance R J K T} {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def Dvec (run : PolicyRun I γ x P) (ω : Ω) : Fin K → Fin T :=
  fun r => run.D r ω

lemma measurableSet_Dvec_eq (run : PolicyRun I γ x P) (d : Fin K → Fin T) :
    MeasurableSet {ω | Dvec run ω = d} := by
  have h : {ω | Dvec run ω = d} = ⋂ r : Fin K, {ω | run.D r ω = d r} := by
    ext ω; simp [Dvec, funext_iff]
  rw [h]
  exact MeasurableSet.iInter fun r => (run.measurable_D r) (measurableSet_singleton (d r))

lemma measurableSet_Dvec_event (run : PolicyRun I γ x P) (E : (Fin K → Fin T) → Prop) :
    MeasurableSet {ω | E (Dvec run ω)} := by
  have h : {ω | E (Dvec run ω)} = ⋃ d ∈ Finset.univ.filter E, {ω | Dvec run ω = d} := by
    ext ω; simp
  rw [h]
  exact Finset.measurableSet_biUnion _ fun d _ => measurableSet_Dvec_eq run d

lemma measureReal_Dvec_event (run : PolicyRun I γ x P) (E : (Fin K → Fin T) → Prop) :
    P.real {ω | E (Dvec run ω)} = I.chain.prob E := by
  have hEq : {ω | E (Dvec run ω)} = ⋃ d ∈ Finset.univ.filter E, {ω | Dvec run ω = d} := by
    ext ω; simp
  rw [hEq, measureReal_biUnion_finset]
  · unfold DemandChain.prob
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · have hset : {ω | Dvec run ω = d} = {ω | ∀ k, run.D k ω = d k} := by
        ext ω; simp [Dvec, funext_iff]
      rw [hset, run.law_D d]
    · rfl
  · intro d₁ _ d₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  · intro d _; exact measurableSet_Dvec_eq run d

lemma sum_pathProb_eq_one (run : PolicyRun I γ x P) :
    ∑ d : Fin K → Fin T, I.chain.pathProb d = 1 := by
  have h := measureReal_Dvec_event run (fun _ => True)
  have huniv : ({ω | True} : Set Ω) = Set.univ := rfl
  rw [huniv, probReal_univ] at h
  simp only [DemandChain.prob, ↓reduceIte] at h
  exact h.symm

lemma integral_cond_Dvec (run : PolicyRun I γ x P) (E : (Fin K → Fin T) → Prop)
    (g : (Fin K → Fin T) → ℝ) :
    ∫ ω, g (Dvec run ω) ∂(ProbabilityTheory.cond P {ω | E (Dvec run ω)}) =
      (∑ d, if E d then g d * I.chain.pathProb d else 0) / I.chain.prob E := by
  set S : Set Ω := {ω | E (Dvec run ω)}
  by_cases hE0 : P S = 0
  · have hprob0 : I.chain.prob E = 0 := by
      rw [← measureReal_Dvec_event run E]
      change (P S).toReal = 0
      rw [hE0]; simp
    have hcond0 : ProbabilityTheory.cond P S = 0 := by
      simp [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hE0]
    rw [hcond0, integral_zero_measure, hprob0, div_zero]
  · have hcond : ProbabilityTheory.cond P S = (P S)⁻¹ • P.restrict S := rfl
    rw [hcond, integral_smul_measure, ENNReal.toReal_inv]
    have hP_real : (P S).toReal = I.chain.prob E := measureReal_Dvec_event run E
    rw [hP_real, smul_eq_mul, inv_mul_eq_div]
    congr 1
    have hEq : S = ⋃ d ∈ Finset.univ.filter E, {ω | Dvec run ω = d} := by
      ext ω; simp [S]
    rw [hEq, integral_biUnion_finset]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · have hcongr : ∫ ω in {ω | Dvec run ω = d}, g (Dvec run ω) ∂P =
            ∫ _ω in {ω | Dvec run ω = d}, g d ∂P := by
          refine setIntegral_congr_fun (measurableSet_Dvec_eq run d) fun ω hω => ?_
          change Dvec run ω = d at hω
          rw [hω]
        rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
        have hset : {ω | Dvec run ω = d} = {ω | ∀ k, run.D k ω = d k} := by
          ext ω; simp [Dvec, funext_iff]
        rw [hset, run.law_D d]
      · rfl
    · intro d _; exact measurableSet_Dvec_eq run d
    · intro d₁ _ d₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
    · intro d _
      have hcongr : IntegrableOn (fun ω => g (Dvec run ω)) {ω | Dvec run ω = d} P ↔
          IntegrableOn (fun _ => g d) {ω | Dvec run ω = d} P := by
        refine integrableOn_congr_fun (fun ω hω => ?_) (measurableSet_Dvec_eq run d)
        change Dvec run ω = d at hω
        rw [hω]
      rw [hcongr]
      exact integrableOn_const

lemma ae_pathProb_pos (run : PolicyRun I γ x P) :
    ∀ᵐ ω ∂P, 0 < I.chain.pathProb (Dvec run ω) := by
  rw [ae_iff]
  have hsub : {ω | ¬ 0 < I.chain.pathProb (Dvec run ω)} ⊆
      ⋃ d ∈ Finset.univ.filter (fun d : Fin K → Fin T => I.chain.pathProb d = 0),
        {ω | Dvec run ω = d} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_lt] at hω
    have h0 : I.chain.pathProb (Dvec run ω) = 0 :=
      le_antisymm hω (pathProb_nonneg I.chain _)
    simp [h0]
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_finset]
  · simp only [Finset.sum_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    intro d hd
    have hreal : P.real {ω | Dvec run ω = d} = 0 := by
      have hset : {ω | Dvec run ω = d} = {ω | ∀ k, run.D k ω = d k} := by
        ext ω; simp [Dvec, funext_iff]
      rw [hset, run.law_D d, hd]
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top P _)
  · intro d₁ _ d₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  · intro d _; exact measurableSet_Dvec_eq run d

lemma meanN_nonneg (hx : I.Feasible x) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (i : R) (k : Fin K) (t q : Fin T) :
    0 ≤ I.meanN γ x i k t q := by
  unfold Instance.meanN
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hγ.1 (hx.nonneg k j t q))

lemma meanN_le_one (hx : I.Feasible x) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (i : R) (k : Fin K) (t q : Fin T) :
    I.meanN γ x i k t q ≤ 1 := by
  unfold Instance.meanN
  calc ∑ j : J, (I.a i j : ℝ) * (γ * x k j t q)
      ≤ ∑ j : J, I.lam k t j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have ha : (I.a i j : ℝ) ≤ 1 := by
          unfold Instance.a; split_ifs <;> norm_num
        have hxle : γ * x k j t q ≤ I.lam k t j := by
          calc γ * x k j t q ≤ 1 * x k j t q :=
                mul_le_mul_of_nonneg_right hγ.2 (hx.nonneg k j t q)
            _ = x k j t q := one_mul _
            _ ≤ I.lam k t j := hx.le_lam k j t q
        calc (I.a i j : ℝ) * (γ * x k j t q)
            ≤ 1 * (γ * x k j t q) :=
              mul_le_mul_of_nonneg_right ha (mul_nonneg hγ.1 (hx.nonneg k j t q))
          _ = γ * x k j t q := one_mul _
          _ ≤ I.lam k t j := hxle
    _ = 1 := I.lam_sum k t

noncomputable def Vdet (I : Instance R J K T) (γ : ℝ) (x : Fin K → J → Fin T → Fin T → ℝ)
    (i : R) (m : ℕ) (d : Fin K → Fin T) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s : Fin T, ∑ p : Fin T,
    if I.chain.reach v s p d then I.meanN γ x i v s p else 0

lemma V_eq_Vdet (run : PolicyRun I γ x P) (i : R) (m : ℕ) (ω : Ω) :
    run.V i m ω = Vdet I γ x i m (Dvec run ω) := by
  unfold PolicyRun.V Vdet
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun p _ => ?_
  have hmem : ω ∈ run.Psi v s p ↔ I.chain.reach v s p (Dvec run ω) := Iff.rfl
  simp [hmem]

def rangeEvent (m ℓ : ℕ) (d₀ d' : Fin K → Fin T) : Prop :=
  ∀ r : Fin K, ℓ ≤ (r : ℕ) + 1 → (r : ℕ) + 1 ≤ m → d' r = d₀ r

lemma M_eq_sum_condProb (run : PolicyRun I γ x P) (i : R) (m ℓ : ℕ) (ω : Ω) :
    run.M i m ℓ ω =
      ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s : Fin T, ∑ p : Fin T,
        I.meanN γ x i v s p *
          I.chain.condProb (I.chain.reach v s p) (rangeEvent m ℓ (Dvec run ω)) := by
  unfold PolicyRun.M
  have hset : {ω' | ∀ r : Fin K, ℓ ≤ (r : ℕ) + 1 → (r : ℕ) + 1 ≤ m → run.D r ω' = run.D r ω} =
      {ω' | rangeEvent m ℓ (Dvec run ω) (Dvec run ω')} := by
    ext ω'; rfl
  rw [hset]
  have hV : (fun ω' => run.V i m ω') = fun ω' => Vdet I γ x i m (Dvec run ω') :=
    funext (V_eq_Vdet run i m)
  rw [hV, integral_cond_Dvec]
  unfold Vdet DemandChain.condProb DemandChain.prob
  have hnum :
      (∑ d, if rangeEvent m ℓ (Dvec run ω) d then
          (∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s : Fin T, ∑ p : Fin T,
            if I.chain.reach v s p d then I.meanN γ x i v s p else 0) * I.chain.pathProb d else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s : Fin T, ∑ p : Fin T,
        I.meanN γ x i v s p *
          (∑ d, if I.chain.reach v s p d ∧ rangeEvent m ℓ (Dvec run ω) d then I.chain.pathProb d else 0) := by
    have hstep : ∀ d : Fin K → Fin T,
        (if rangeEvent m ℓ (Dvec run ω) d then
          (∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s : Fin T, ∑ p : Fin T,
            if I.chain.reach v s p d then I.meanN γ x i v s p else 0) * I.chain.pathProb d else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s : Fin T, ∑ p : Fin T,
          I.meanN γ x i v s p *
            (if I.chain.reach v s p d ∧ rangeEvent m ℓ (Dvec run ω) d then I.chain.pathProb d else 0) := by
      intro d
      by_cases hE : rangeEvent m ℓ (Dvec run ω) d
      · rw [if_pos hE, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hR : I.chain.reach v s p d
        · rw [if_pos hR, if_pos ⟨hR, hE⟩]
        · rw [if_neg hR, if_neg (fun h => hR h.1), zero_mul, mul_zero]
      · rw [if_neg hE]
        symm
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun s _ =>
          Finset.sum_eq_zero fun p _ => ?_
        rw [if_neg (fun h => hE h.2), mul_zero]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum]
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_div_assoc]
  congr 2
  refine Finset.sum_congr rfl fun d _ => by split_ifs <;> rfl

lemma geom_sum_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 - ε) ^ j ≤ 1 / ε := by
  have hne : (1 - ε : ℝ) ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have hnn : 0 ≤ (1 - ε) ^ n := pow_nonneg (by linarith) n
  have hden : (1 - ε) - 1 = -ε := by ring
  rw [hden, div_neg]
  have hrew : -(((1 - ε) ^ n - 1) / ε) = (1 - (1 - ε) ^ n) / ε := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hε)

end PolicyRunHelpers

end LemmaJ3Aux

theorem solution {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {K T : ℕ} {I : Instance R J K T} {ε : ℝ} (hε : 0 < ε) (hmin : I.chain.Minorized ε) {γ : ℝ}
    {x : Fin K → J → Fin T → Fin T → ℝ} (hx : I.Feasible x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I γ x P) (i : R) (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hm : ℓ + 1 ≤ m) (hmK : m ≤ K) :
    ∀ᵐ ω ∂P, |run.M i m ℓ ω - run.M i m (ℓ + 1) ω| ≤ 2 / ε ^ 3 := by
  filter_upwards [LemmaJ3Aux.ae_pathProb_pos run] with ω hωpos
  set d := LemmaJ3Aux.Dvec run ω
  have hTpos : 0 < T := I.chain.D0.pos
  by_cases hT1 : T = 1
  · have hsub : Subsingleton (Fin T) := by subst hT1; infer_instance
    have hPeq : LemmaJ3Aux.rangeEvent m ℓ d = LemmaJ3Aux.rangeEvent m (ℓ + 1) d := by
      funext d'
      apply propext
      constructor <;> intro _ r _ _ <;> exact Subsingleton.elim _ _
    rw [LemmaJ3Aux.M_eq_sum_condProb run i m ℓ ω, LemmaJ3Aux.M_eq_sum_condProb run i m (ℓ + 1) ω]
    change |∑ v ∈ _, ∑ s, ∑ p, I.meanN γ x i v s p *
          I.chain.condProb (I.chain.reach v s p) (LemmaJ3Aux.rangeEvent m ℓ d) -
        ∑ v ∈ _, ∑ s, ∑ p, I.meanN γ x i v s p *
          I.chain.condProb (I.chain.reach v s p) (LemmaJ3Aux.rangeEvent m (ℓ + 1) d)| ≤ 2 / ε ^ 3
    rw [hPeq, sub_self, abs_zero]
    positivity
  have hT2 : 2 ≤ T := by omega
  have hK2 : 2 ≤ K := by omega
  have hTeps : (T : ℝ) * ε ≤ 1 := by
    let k1 : Fin K := ⟨1, by omega⟩
    have hk1_ne : (k1 : ℕ) ≠ 0 := by dsimp [k1]; omega
    have h := hmin k1 hk1_ne I.chain.D0
    calc (T : ℝ) * ε = ∑ _p : Fin T, ε := by simp
      _ ≤ ∑ p : Fin T, I.chain.trans k1 I.chain.D0 p := Finset.sum_le_sum fun p _ => h p
      _ = 1 := I.chain.trans_sum k1 I.chain.D0
  have hT_le_inv : (T : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr hTeps
  have h2eps : 2 * ε ≤ 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    nlinarith
  have h2_le_inv : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr h2eps
  have hε1 : ε ≤ 1 := by linarith
  set P₁ := LemmaJ3Aux.rangeEvent m ℓ d
  set P₂ := LemmaJ3Aux.rangeEvent m (ℓ + 1) d
  have hP₁_d : P₁ d := fun r _ _ => rfl
  have hP₂_d : P₂ d := fun r _ _ => rfl
  have hP₁_pos : 0 < I.chain.prob P₁ := by
    unfold DemandChain.prob
    calc (0 : ℝ) < I.chain.pathProb d := hωpos
      _ = if P₁ d then I.chain.pathProb d else 0 := (if_pos hP₁_d).symm
      _ ≤ ∑ d', if P₁ d' then I.chain.pathProb d' else 0 :=
          Finset.single_le_sum (f := fun d' => if P₁ d' then I.chain.pathProb d' else 0)
            (fun d' _ => by
              split_ifs; exacts [LemmaJ3Aux.pathProb_nonneg I.chain d', le_rfl]) (Finset.mem_univ d)
  have hP₂_pos : 0 < I.chain.prob P₂ := by
    unfold DemandChain.prob
    calc (0 : ℝ) < I.chain.pathProb d := hωpos
      _ = if P₂ d then I.chain.pathProb d else 0 := (if_pos hP₂_d).symm
      _ ≤ ∑ d', if P₂ d' then I.chain.pathProb d' else 0 :=
          Finset.single_le_sum (f := fun d' => if P₂ d' then I.chain.pathProb d' else 0)
            (fun d' _ => by
              split_ifs; exacts [LemmaJ3Aux.pathProb_nonneg I.chain d', le_rfl]) (Finset.mem_univ d)
  rw [LemmaJ3Aux.M_eq_sum_condProb run i m ℓ ω, LemmaJ3Aux.M_eq_sum_condProb run i m (ℓ + 1) ω]
  change |∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s, ∑ p,
        I.meanN γ x i v s p * I.chain.condProb (I.chain.reach v s p) P₁ -
      ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s, ∑ p,
        I.meanN γ x i v s p * I.chain.condProb (I.chain.reach v s p) P₂| ≤ 2 / ε ^ 3
  -- Combine into a single sum and apply triangle inequality
  have hstep1 :
      |∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s, ∑ p,
          I.meanN γ x i v s p * I.chain.condProb (I.chain.reach v s p) P₁ -
        ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s, ∑ p,
          I.meanN γ x i v s p * I.chain.condProb (I.chain.reach v s p) P₂| ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s, ∑ p,
        I.meanN γ x i v s p *
          |I.chain.condProb (I.chain.reach v s p) P₁ - I.chain.condProb (I.chain.reach v s p) P₂| := by
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_of_nonneg (LemmaJ3Aux.meanN_nonneg hx run.gamma_mem i v s p)]
  -- Terms with ℓ + 1 ≤ v vanish
  have hvanish : ∀ v : Fin K, ℓ + 1 ≤ (v : ℕ) → (v : ℕ) < m → ∀ s p,
      I.chain.condProb (I.chain.reach v s p) P₁ = I.chain.condProb (I.chain.reach v s p) P₂ := by
    intro v hv hvm s p
    have hdet : ∀ d', P₂ d' → (I.chain.reach v s p d' ↔ I.chain.reach v s p d) := by
      intro d' hd'
      unfold DemandChain.reach
      have hdv : d' v = d v := hd' v (by omega) (by omega)
      have hv0 : (v : ℕ) ≠ 0 := by omega
      have hprev : I.chain.prev d' v = I.chain.prev d v := by
        unfold DemandChain.prev
        rw [dif_neg hv0, dif_neg hv0]
        exact hd' ⟨(v : ℕ) - 1, by omega⟩ (by show ℓ + 1 ≤ (v : ℕ) - 1 + 1; omega)
          (by show (v : ℕ) - 1 + 1 ≤ m; omega)
      rw [hdv, hprev]
    have hdet1 : ∀ d', P₁ d' → (I.chain.reach v s p d' ↔ I.chain.reach v s p d) :=
      fun d' hd' => hdet d' (fun r hr1 hr2 => hd' r (by omega) hr2)
    have heval : ∀ (Q : (Fin K → Fin T) → Prop), 0 < I.chain.prob Q →
        (∀ d', Q d' → (I.chain.reach v s p d' ↔ I.chain.reach v s p d)) →
        I.chain.condProb (I.chain.reach v s p) Q = if I.chain.reach v s p d then 1 else 0 := by
      intro Q hQpos hQdet
      unfold DemandChain.condProb
      by_cases hRd : I.chain.reach v s p d
      · rw [if_pos hRd]
        have hnum : I.chain.prob (fun d' => I.chain.reach v s p d' ∧ Q d') = I.chain.prob Q := by
          unfold DemandChain.prob
          refine Finset.sum_congr rfl fun d' _ => ?_
          by_cases hQd' : Q d'
          · rw [if_pos hQd', if_pos ⟨(hQdet d' hQd').mpr hRd, hQd'⟩]
          · rw [if_neg hQd', if_neg (fun h => hQd' h.2)]
        rw [hnum, div_self (ne_of_gt hQpos)]
      · rw [if_neg hRd]
        have hnum : I.chain.prob (fun d' => I.chain.reach v s p d' ∧ Q d') = 0 := by
          unfold DemandChain.prob
          refine Finset.sum_eq_zero fun d' _ => ?_
          by_cases hQd' : Q d'
          · rw [if_neg (fun h => hRd ((hQdet d' hQd').mp h.1))]
          · rw [if_neg (fun h => hQd' h.2)]
        rw [hnum, zero_div]
    rw [heval P₁ hP₁_pos hdet1, heval P₂ hP₂_pos hdet]
  -- Split {v < m} into {v < ℓ}, {v = ℓ}, and {ℓ + 1 ≤ v < m}
  let v₀ : Fin K := ⟨ℓ, by omega⟩
  let Slt : Finset (Fin K) := Finset.univ.filter (fun v : Fin K => (v : ℕ) < ℓ)
  have hsum_split :
      ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s, ∑ p,
          I.meanN γ x i v s p *
            |I.chain.condProb (I.chain.reach v s p) P₁ - I.chain.condProb (I.chain.reach v s p) P₂| =
      (∑ v ∈ Slt, ∑ s, ∑ p,
          I.meanN γ x i v s p *
            |I.chain.condProb (I.chain.reach v s p) P₁ - I.chain.condProb (I.chain.reach v s p) P₂|) +
      (∑ s, ∑ p,
          I.meanN γ x i v₀ s p *
            |I.chain.condProb (I.chain.reach v₀ s p) P₁ - I.chain.condProb (I.chain.reach v₀ s p) P₂|) := by
    have hsub : Finset.univ.filter (fun v : Fin K => (v : ℕ) ≤ ℓ) = insert v₀ Slt := by
      ext v; simp [Slt, v₀, Fin.ext_iff]; omega
    have hnotmem : v₀ ∉ Slt := by simp [Slt, v₀]
    have hfilter_eq :
        ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s, ∑ p,
            I.meanN γ x i v s p *
              |I.chain.condProb (I.chain.reach v s p) P₁ - I.chain.condProb (I.chain.reach v s p) P₂| =
        ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) ≤ ℓ), ∑ s, ∑ p,
            I.meanN γ x i v s p *
              |I.chain.condProb (I.chain.reach v s p) P₁ - I.chain.condProb (I.chain.reach v s p) P₂| := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        omega
      · intro v hv hvnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hvnot
        refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun p _ => ?_
        rw [hvanish v (by omega) hv s p, sub_self, abs_zero, mul_zero]
    rw [hfilter_eq, hsub, Finset.sum_insert hnotmem, add_comm]
  -- Bound the v = ℓ term by T²
  have hterm_eq :
      ∑ s : Fin T, ∑ p : Fin T,
          I.meanN γ x i v₀ s p *
            |I.chain.condProb (I.chain.reach v₀ s p) P₁ - I.chain.condProb (I.chain.reach v₀ s p) P₂| ≤
        (T : ℝ) ^ 2 := by
    calc ∑ s : Fin T, ∑ p : Fin T,
            I.meanN γ x i v₀ s p *
              |I.chain.condProb (I.chain.reach v₀ s p) P₁ - I.chain.condProb (I.chain.reach v₀ s p) P₂|
        ≤ ∑ _s : Fin T, ∑ _p : Fin T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun p _ => ?_
          have h1 := LemmaJ3Aux.meanN_nonneg hx run.gamma_mem i v₀ s p
          have h2 := LemmaJ3Aux.meanN_le_one hx run.gamma_mem i v₀ s p
          have ha1 := LemmaJ3Aux.condProb_nonneg I.chain (I.chain.reach v₀ s p) P₁
          have ha2 := LemmaJ3Aux.condProb_le_one I.chain (I.chain.reach v₀ s p) P₁
          have hb1 := LemmaJ3Aux.condProb_nonneg I.chain (I.chain.reach v₀ s p) P₂
          have hb2 := LemmaJ3Aux.condProb_le_one I.chain (I.chain.reach v₀ s p) P₂
          have habs : |I.chain.condProb (I.chain.reach v₀ s p) P₁ -
              I.chain.condProb (I.chain.reach v₀ s p) P₂| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          calc I.meanN γ x i v₀ s p *
                |I.chain.condProb (I.chain.reach v₀ s p) P₁ - I.chain.condProb (I.chain.reach v₀ s p) P₂|
              ≤ 1 * 1 := mul_le_mul h2 habs (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (T : ℝ) ^ 2 := by simp [sq]
  -- Bound the v < ℓ terms using Markov property and Lemma J.2
  let k₁ : Fin K := ⟨ℓ - 1, by omega⟩
  let k₂ : Fin K := ⟨ℓ, by omega⟩
  let B₁ (d' : Fin K → Fin T) : Prop := ∀ r : Fin K, k₁ < r → (r : ℕ) + 1 ≤ m → d' r = d r
  let B₂ (d' : Fin K → Fin T) : Prop := ∀ r : Fin K, k₂ < r → (r : ℕ) + 1 ≤ m → d' r = d r
  have hP₁_eq : P₁ = fun d' => d' k₁ = d k₁ ∧ B₁ d' := by
    funext d'; apply propext
    constructor
    · intro hd'
      refine ⟨hd' k₁ (by dsimp [k₁]; omega) (by dsimp [k₁]; omega), fun r hr hrm => ?_⟩
      exact hd' r (by show ℓ ≤ (r : ℕ) + 1; have : (k₁ : ℕ) < (r : ℕ) := hr; dsimp [k₁] at this; omega) hrm
    · rintro ⟨hk, hB⟩ r hr1 hr2
      by_cases heq : r = k₁
      · rw [heq]; exact hk
      · have hgt : k₁ < r := by
          show (k₁ : ℕ) < (r : ℕ)
          have hne : (r : ℕ) ≠ (k₁ : ℕ) := fun h => heq (Fin.ext h)
          dsimp [k₁] at hne ⊢; omega
        exact hB r hgt hr2
  have hP₂_eq : P₂ = fun d' => d' k₂ = d k₂ ∧ B₂ d' := by
    funext d'; apply propext
    constructor
    · intro hd'
      refine ⟨hd' k₂ (by dsimp [k₂]; omega) (by dsimp [k₂]; omega), fun r hr hrm => ?_⟩
      exact hd' r (by show ℓ + 1 ≤ (r : ℕ) + 1; have : (k₂ : ℕ) < (r : ℕ) := hr; dsimp [k₂] at this; omega) hrm
    · rintro ⟨hk, hB⟩ r hr1 hr2
      by_cases heq : r = k₂
      · rw [heq]; exact hk
      · have hgt : k₂ < r := by
          show (k₂ : ℕ) < (r : ℕ)
          have hne : (r : ℕ) ≠ (k₂ : ℕ) := fun h => heq (Fin.ext h)
          dsimp [k₂] at hne ⊢; omega
        exact hB r hgt hr2
  have hB₁_dep : ∀ d₁ d₂, (∀ r : Fin K, k₁ < r → d₁ r = d₂ r) → (B₁ d₁ ↔ B₁ d₂) := by
    intro d₁ d₂ h; constructor <;> intro hB r hr1 hr2
    · rw [← h r hr1]; exact hB r hr1 hr2
    · rw [h r hr1]; exact hB r hr1 hr2
  have hB₂_dep : ∀ d₁ d₂, (∀ r : Fin K, k₂ < r → d₁ r = d₂ r) → (B₂ d₁ ↔ B₂ d₂) := by
    intro d₁ d₂ h; constructor <;> intro hB r hr1 hr2
    · rw [← h r hr1]; exact hB r hr1 hr2
    · rw [h r hr1]; exact hB r hr1 hr2
  have hreach_dep : ∀ (v k₀ : Fin K), v ≤ k₀ → ∀ s p d₁ d₂,
      (∀ r : Fin K, r ≤ k₀ → d₁ r = d₂ r) →
      (I.chain.reach v s p d₁ ↔ I.chain.reach v s p d₂) := by
    intro v k₀ hvk s p d₁ d₂ h
    unfold DemandChain.reach
    rw [h v hvk, LemmaJ3Aux.prev_congr I.chain fun r hr => h r (le_trans (le_of_lt hr) hvk)]
  have hP₁_pos' : 0 < I.chain.prob (fun d' => d' k₁ = d k₁ ∧ B₁ d') := by rwa [← hP₁_eq]
  have hP₂_pos' : 0 < I.chain.prob (fun d' => d' k₂ = d k₂ ∧ B₂ d') := by rwa [← hP₂_eq]
  have hsum1 : ∑ d' : Fin K → Fin T, I.chain.pathProb d' = 1 := LemmaJ3Aux.sum_pathProb_eq_one run
  have hterm_lt :
      ∑ v ∈ Slt, ∑ s : Fin T, ∑ p : Fin T,
          I.meanN γ x i v s p *
            |I.chain.condProb (I.chain.reach v s p) P₁ - I.chain.condProb (I.chain.reach v s p) P₂| ≤
        (T : ℝ) * ((1 / ε) * (1 / ε) + (1 / ε) * ((1 - ε) / ε)) := by
    have hinner : ∀ v ∈ Slt, ∀ s : Fin T,
        ∑ p : Fin T, I.meanN γ x i v s p *
            |I.chain.condProb (I.chain.reach v s p) P₁ - I.chain.condProb (I.chain.reach v s p) P₂| ≤
          (1 / ε) * (1 - ε) ^ (ℓ - 1 - (v : ℕ)) + (1 / ε) * (1 - ε) ^ (ℓ - (v : ℕ)) := by
      intro v hv s
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hvk₁ : v ≤ k₁ := by show (v : ℕ) ≤ (k₁ : ℕ); dsimp [k₁]; omega
      have hvk₂ : v < k₂ := by show (v : ℕ) < (k₂ : ℕ); dsimp [k₂]; omega
      calc ∑ p : Fin T, I.meanN γ x i v s p *
              |I.chain.condProb (I.chain.reach v s p) P₁ - I.chain.condProb (I.chain.reach v s p) P₂|
          ≤ ∑ p : Fin T,
              (|I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁) -
                  I.chain.prob (I.chain.reach v s p)| +
               |I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₂ = d k₂) -
                  I.chain.prob (I.chain.reach v s p)|) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have h1 : I.chain.condProb (I.chain.reach v s p) P₁ =
                I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁) := by
              rw [hP₁_eq]
              exact LemmaJ3Aux.condProb_markov_eq I.chain k₁ (d k₁)
                (hreach_dep v k₁ hvk₁ s p) hB₁_dep hP₁_pos'
            have h2 : I.chain.condProb (I.chain.reach v s p) P₂ =
                I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₂ = d k₂) := by
              rw [hP₂_eq]
              exact LemmaJ3Aux.condProb_markov_eq I.chain k₂ (d k₂)
                (hreach_dep v k₂ (le_of_lt hvk₂) s p) hB₂_dep hP₂_pos'
            rw [h1, h2]
            calc I.meanN γ x i v s p *
                  |I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁) -
                    I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₂ = d k₂)|
                ≤ 1 * |I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁) -
                    I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₂ = d k₂)| :=
                  mul_le_mul_of_nonneg_right (LemmaJ3Aux.meanN_le_one hx run.gamma_mem i v s p)
                    (abs_nonneg _)
              _ = |I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁) -
                    I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₂ = d k₂)| := one_mul _
              _ ≤ _ := by
                  have htri := abs_sub_le
                    (I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁))
                    (I.chain.prob (I.chain.reach v s p))
                    (I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₂ = d k₂))
                  rwa [abs_sub_comm (I.chain.prob (I.chain.reach v s p))] at htri
        _ = (∑ p : Fin T, |I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁) -
                I.chain.prob (I.chain.reach v s p)|) +
            (∑ p : Fin T, |I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₂ = d k₂) -
                I.chain.prob (I.chain.reach v s p)|) := Finset.sum_add_distrib
        _ ≤ (1 / ε) * (1 - ε) ^ (ℓ - 1 - (v : ℕ)) + (1 / ε) * (1 - ε) ^ (ℓ - (v : ℕ)) := by
            refine add_le_add ?_ ?_
            · by_cases hlt : v < k₁
              · simpa [k₁] using CalendarDependentRM.lemma_J_2 I.chain hε hmin v k₁ hlt s (d k₁)
              · have heq : (v : ℕ) = ℓ - 1 := by
                  have h1 : (v : ℕ) ≤ ℓ - 1 := hvk₁
                  have h2 : ¬ (v : ℕ) < ℓ - 1 := hlt
                  omega
                have hexp : ℓ - 1 - (v : ℕ) = 0 := by omega
                rw [hexp, pow_zero, mul_one]
                calc ∑ p : Fin T, |I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁) -
                        I.chain.prob (I.chain.reach v s p)|
                    ≤ ∑ p : Fin T, (I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁) +
                        I.chain.prob (I.chain.reach v s p)) := by
                      refine Finset.sum_le_sum fun p _ => ?_
                      have h1 := LemmaJ3Aux.condProb_nonneg I.chain (I.chain.reach v s p)
                        (fun d' => d' k₁ = d k₁)
                      have h2 := LemmaJ3Aux.prob_nonneg I.chain (I.chain.reach v s p)
                      rw [abs_le]; constructor <;> linarith
                  _ = (∑ p : Fin T, I.chain.condProb (I.chain.reach v s p) (fun d' => d' k₁ = d k₁)) +
                      (∑ p : Fin T, I.chain.prob (I.chain.reach v s p)) := Finset.sum_add_distrib
                  _ ≤ 1 + 1 := add_le_add
                        (LemmaJ3Aux.sum_condProb_reach_le_one I.chain v s _)
                        (LemmaJ3Aux.sum_prob_reach_le_one I.chain v s hsum1)
                  _ = 2 := by norm_num
                  _ ≤ 1 / ε := h2_le_inv
            · simpa [k₂] using CalendarDependentRM.lemma_J_2 I.chain hε hmin v k₂ hvk₂ s (d k₂)
    have hgeom1 : ∑ v ∈ Slt, (1 - ε) ^ (ℓ - 1 - (v : ℕ)) ≤ 1 / ε := by
      have hbi : ∑ v ∈ Slt, (1 - ε) ^ (ℓ - 1 - (v : ℕ)) = ∑ j ∈ Finset.range ℓ, (1 - ε) ^ j := by
        refine Finset.sum_bij (fun v _ => ℓ - 1 - (v : ℕ)) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [Finset.mem_range]; omega
        · intro v₁ hv₁ v₂ hv₂ heq
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          apply Fin.ext; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          refine ⟨⟨ℓ - 1 - j, by omega⟩, ?_, ?_⟩
          · simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · dsimp; omega
        · intro _ _; rfl
      rw [hbi]
      exact LemmaJ3Aux.geom_sum_le hε hε1 ℓ
    have hgeom2 : ∑ v ∈ Slt, (1 - ε) ^ (ℓ - (v : ℕ)) ≤ (1 - ε) / ε := by
      have hpow : ∀ v ∈ Slt, (1 - ε) ^ (ℓ - (v : ℕ)) = (1 - ε) * (1 - ε) ^ (ℓ - 1 - (v : ℕ)) := by
        intro v hv
        simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hexp : ℓ - (v : ℕ) = (ℓ - 1 - (v : ℕ)) + 1 := by omega
        rw [hexp, pow_succ']
      rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
      calc (1 - ε) * ∑ v ∈ Slt, (1 - ε) ^ (ℓ - 1 - (v : ℕ))
          ≤ (1 - ε) * (1 / ε) := mul_le_mul_of_nonneg_left hgeom1 (by linarith)
        _ = (1 - ε) / ε := by ring
    calc ∑ v ∈ Slt, ∑ s : Fin T, ∑ p : Fin T,
            I.meanN γ x i v s p *
              |I.chain.condProb (I.chain.reach v s p) P₁ - I.chain.condProb (I.chain.reach v s p) P₂|
        ≤ ∑ v ∈ Slt, ∑ _s : Fin T,
            ((1 / ε) * (1 - ε) ^ (ℓ - 1 - (v : ℕ)) + (1 / ε) * (1 - ε) ^ (ℓ - (v : ℕ))) :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun s _ => hinner v hv s
      _ = (T : ℝ) * ((1 / ε) * (∑ v ∈ Slt, (1 - ε) ^ (ℓ - 1 - (v : ℕ))) +
            (1 / ε) * (∑ v ∈ Slt, (1 - ε) ^ (ℓ - (v : ℕ)))) := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (T : ℝ) * ((1 / ε) * (1 / ε) + (1 / ε) * ((1 - ε) / ε)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
          · exact mul_le_mul_of_nonneg_left hgeom1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hgeom2 (by positivity)
  -- Final algebraic assembly
  calc |∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s, ∑ p,
          I.meanN γ x i v s p * I.chain.condProb (I.chain.reach v s p) P₁ -
        ∑ v ∈ Finset.univ.filter (fun v : Fin K => (v : ℕ) < m), ∑ s, ∑ p,
          I.meanN γ x i v s p * I.chain.condProb (I.chain.reach v s p) P₂|
      ≤ (T : ℝ) * ((1 / ε) * (1 / ε) + (1 / ε) * ((1 - ε) / ε)) + (T : ℝ) ^ 2 := by
        linarith [hstep1, hsum_split, hterm_lt, hterm_eq]
    _ ≤ (1 / ε) * ((1 / ε) * (1 / ε) + (1 / ε) * ((1 - ε) / ε)) + (1 / ε) ^ 2 := by
        refine add_le_add ?_ ?_
        · refine mul_le_mul_of_nonneg_right hT_le_inv ?_
          have : 0 ≤ 1 - ε := by linarith
          positivity
        · exact pow_le_pow_left₀ (Nat.cast_nonneg _) hT_le_inv 2
    _ = 2 / ε ^ 3 := by
        field_simp [ne_of_gt hε]
        ring
