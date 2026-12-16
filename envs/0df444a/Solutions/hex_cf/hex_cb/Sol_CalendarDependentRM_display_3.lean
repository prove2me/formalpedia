-- Prove2me | solution 1 for CalendarDependentRM.display_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T16:04:49.750605+00:00
-- url     : https://prove2.me/submissions/f2dd8072-25c1-4713-850a-1b9129b54e63

import Mathlib
import Definitions.hex_88.hex_c5.Def_CalendarDependentRM_PolicyRun

open MeasureTheory ProbabilityTheory
open scoped Classical
open CalendarDependentRM

namespace Display3Aux

section DeterministicRem

variable {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)

/-- Pure deterministic version of `PolicyRun.rem` as a function of the demand path and slices. -/
noncomputable def detRem (d : Fin K → Fin T) (sl : Fin K × Fin T → J × (J → Fin T → Bool)) :
    ℕ → R → ℕ
  | 0 => I.c
  | n + 1 =>
    if h : n < T * K then
      have hT : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      have hk : n / T < K := Nat.div_lt_of_lt_mul h
      have ht : n % T < T := Nat.mod_lt n hT
      if (⟨n % T, ht⟩ : Fin T) ≤ d ⟨n / T, hk⟩ ∧
          (sl (⟨n / T, hk⟩, ⟨n % T, ht⟩)).2 (sl (⟨n / T, hk⟩, ⟨n % T, ht⟩)).1
            (I.chain.prev d ⟨n / T, hk⟩) = true ∧
          I.Servable (detRem d sl n) (sl (⟨n / T, hk⟩, ⟨n % T, ht⟩)).1 then
        I.consume (detRem d sl n) (sl (⟨n / T, hk⟩, ⟨n % T, ht⟩)).1
      else detRem d sl n
    else detRem d sl n

lemma detRem_eq_rem {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I γ x P) (ω : Ω) :
    ∀ n, detRem I (fun m => run.D m ω)
      (fun s => (run.req s.1 s.2 ω, fun j q => run.will s.1 s.2 j q ω)) n = run.rem ω n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold detRem PolicyRun.rem
    by_cases h : n < T * K
    · rw [dif_pos h, dif_pos h]
      simp only [ih, PolicyRun.Dprev]
      have hT : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      by_cases hc : (⟨n % T, Nat.mod_lt n hT⟩ : Fin T) ≤ run.D ⟨n / T, Nat.div_lt_of_lt_mul h⟩ ω ∧
          run.will ⟨n / T, Nat.div_lt_of_lt_mul h⟩ ⟨n % T, Nat.mod_lt n hT⟩
            (run.req ⟨n / T, Nat.div_lt_of_lt_mul h⟩ ⟨n % T, Nat.mod_lt n hT⟩ ω)
            (I.chain.prev (fun m => run.D m ω) ⟨n / T, Nat.div_lt_of_lt_mul h⟩) ω = true ∧
          I.Servable (run.rem ω n)
            (run.req ⟨n / T, Nat.div_lt_of_lt_mul h⟩ ⟨n % T, Nat.mod_lt n hT⟩ ω)
      · simp only [hc, ↓reduceIte]
      · simp only [hc, ↓reduceIte]
    · rw [dif_neg h, dif_neg h, ih]

lemma detRem_congr_lt (d : Fin K → Fin T)
    (sl₁ sl₂ : Fin K × Fin T → J × (J → Fin T → Bool)) :
    ∀ n, (∀ s : Fin K × Fin T, (s.1 : ℕ) * T + (s.2 : ℕ) < n → sl₁ s = sl₂ s) →
      detRem I d sl₁ n = detRem I d sl₂ n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hagree
    unfold detRem
    by_cases h : n < T * K
    · rw [dif_pos h, dif_pos h]
      have hT : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      have hk : n / T < K := Nat.div_lt_of_lt_mul h
      have ht : n % T < T := Nat.mod_lt n hT
      have hih := ih (fun s hs => hagree s (Nat.lt_succ_of_lt hs))
      have hsl : sl₁ (⟨n / T, hk⟩, ⟨n % T, ht⟩) = sl₂ (⟨n / T, hk⟩, ⟨n % T, ht⟩) := by
        apply hagree
        show n / T * T + n % T < n + 1
        rw [Nat.div_add_mod' n T]
        exact Nat.lt_succ_self n
      simp only [hih, hsl]
    · rw [dif_neg h, dif_neg h]
      exact ih (fun s hs => hagree s (Nat.lt_succ_of_lt hs))

end DeterministicRem

section MeasureHelpers

variable {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {K T : ℕ} {I : Instance R J K T} {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (run : PolicyRun I γ x P)

lemma discrete_J : DiscreteMeasurableSpace J :=
  ⟨fun s => s.to_countable.measurableSet⟩

def X_D (ω : Ω) : Fin K → Fin T := fun m => run.D m ω

def X_S (s : Fin K × Fin T) (ω : Ω) : J × (J → Fin T → Bool) :=
  (run.req s.1 s.2 ω, fun j q => run.will s.1 s.2 j q ω)

def X_other (s₀ : Fin K × Fin T) (ω : Ω) :
    {s : Fin K × Fin T // s ≠ s₀} → J × (J → Fin T → Bool) :=
  fun s => X_S run s.1 ω

omit [MeasurableSingletonClass J] in
lemma measurable_X_D : Measurable (X_D run) :=
  measurable_pi_lambda _ fun m => run.measurable_D m

omit [MeasurableSingletonClass J] in
lemma measurable_X_S (s : Fin K × Fin T) : Measurable (X_S run s) :=
  (run.measurable_req s.1 s.2).prodMk
    (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun q => run.measurable_will s.1 s.2 j q)

omit [MeasurableSingletonClass J] in
lemma measurable_X_other (s₀ : Fin K × Fin T) : Measurable (X_other run s₀) :=
  measurable_pi_lambda _ fun s => measurable_X_S run s.1

omit [MeasurableSingletonClass J] in
lemma measurable_X_S_all : Measurable (fun ω (s : Fin K × Fin T) => X_S run s ω) :=
  measurable_pi_lambda _ fun s => measurable_X_S run s

/-- For any slice `s₀`, `(D, slices ≠ s₀)` is independent of slice `s₀`. -/
lemma indep_D_other_slice (s₀ : Fin K × Fin T)
    (E₁ : Set ((Fin K → Fin T) × ({s : Fin K × Fin T // s ≠ s₀} → J × (J → Fin T → Bool))))
    (E₂ : Set (J × (J → Fin T → Bool))) :
    P (((fun ω => (X_D run ω, X_other run s₀ ω)) ⁻¹' E₁) ∩ ((X_S run s₀) ⁻¹' E₂)) =
    P ((fun ω => (X_D run ω, X_other run s₀ ω)) ⁻¹' E₁) * P ((X_S run s₀) ⁻¹' E₂) := by
  have : DiscreteMeasurableSpace J := discrete_J
  have hpoint : ∀ (d : Fin K → Fin T)
      (o : {s : Fin K × Fin T // s ≠ s₀} → J × (J → Fin T → Bool)),
      P (((X_D run) ⁻¹' {d} ∩ (X_other run s₀) ⁻¹' {o}) ∩ (X_S run s₀) ⁻¹' E₂) =
      P ((X_D run) ⁻¹' {d} ∩ (X_other run s₀) ⁻¹' {o}) * P ((X_S run s₀) ⁻¹' E₂) := by
    intro d o
    let A_o : Set (Fin K × Fin T → J × (J → Fin T → Bool)) :=
      {sl | ∀ s : {s : Fin K × Fin T // s ≠ s₀}, sl s.1 = o s}
    let A_cur : Set (Fin K × Fin T → J × (J → Fin T → Bool)) :=
      {sl | sl s₀ ∈ E₂}
    have hpre_o : (X_other run s₀) ⁻¹' {o} = (fun ω s => X_S run s ω) ⁻¹' A_o := by
      ext ω; simp [A_o, X_other, funext_iff]
    have hpre_cur : (X_S run s₀) ⁻¹' E₂ = (fun ω s => X_S run s ω) ⁻¹' A_cur := by
      ext ω; simp [A_cur]
    have hD1 : P ((X_D run) ⁻¹' {d} ∩ ((X_other run s₀) ⁻¹' {o} ∩ (X_S run s₀) ⁻¹' E₂)) =
        P ((X_D run) ⁻¹' {d}) * P ((X_other run s₀) ⁻¹' {o} ∩ (X_S run s₀) ⁻¹' E₂) := by
      rw [hpre_o, hpre_cur, ← Set.preimage_inter]
      exact run.indep_D.measure_inter_preimage_eq_mul _ _
        (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)
    have hD2 : P ((X_D run) ⁻¹' {d} ∩ (X_other run s₀) ⁻¹' {o}) =
        P ((X_D run) ⁻¹' {d}) * P ((X_other run s₀) ⁻¹' {o}) := by
      rw [hpre_o]
      exact run.indep_D.measure_inter_preimage_eq_mul _ _
        (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)
    -- Independence of X_other s₀ and X_S s₀ from run.indep_slices
    have hind_slices : IndepFun (X_other run s₀) (X_S run s₀) P := by
      have hdisj : Disjoint (Finset.univ.erase s₀) {s₀} := by simp
      have hind_fin := run.indep_slices.indepFun_finset (Finset.univ.erase s₀) {s₀} hdisj
        (fun s => measurable_X_S run s)
      let φ₁ : (∀ _ : Finset.univ.erase s₀, J × (J → Fin T → Bool)) →
          ({s : Fin K × Fin T // s ≠ s₀} → J × (J → Fin T → Bool)) :=
        fun f s => f ⟨s.1, by simp [s.2]⟩
      let φ₂ : (∀ _ : ({s₀} : Finset (Fin K × Fin T)), J × (J → Fin T → Bool)) →
          J × (J → Fin T → Bool) :=
        fun f => f ⟨s₀, by simp⟩
      exact hind_fin.comp (measurable_of_countable φ₁) (measurable_of_countable φ₂)
    have hS : P ((X_other run s₀) ⁻¹' {o} ∩ (X_S run s₀) ⁻¹' E₂) =
        P ((X_other run s₀) ⁻¹' {o}) * P ((X_S run s₀) ⁻¹' E₂) :=
      hind_slices.measure_inter_preimage_eq_mul _ _
        (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)
    rw [Set.inter_assoc, hD1, hS, ← mul_assoc, ← hD2]
  -- Decompose E₁ as finite disjoint union of singletons
  let α := (Fin K → Fin T) × ({s : Fin K × Fin T // s ≠ s₀} → J × (J → Fin T → Bool))
  let S₁ : Finset α := E₁.toFinite.toFinset
  have hE1_eq : (fun ω => (X_D run ω, X_other run s₀ ω)) ⁻¹' E₁ =
      ⋃ p ∈ S₁, ((X_D run) ⁻¹' {p.1} ∩ (X_other run s₀) ⁻¹' {p.2}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
      S₁, Set.Finite.mem_toFinset]
    constructor
    · intro h; exact ⟨(X_D run ω, X_other run s₀ ω), h, rfl, rfl⟩
    · rintro ⟨⟨d, o⟩, hp, hd, ho⟩
      dsimp only at hd ho
      rw [hd, ho]
      exact hp
  have hdisj1 : Set.PairwiseDisjoint (S₁ : Set α)
      (fun p => (X_D run) ⁻¹' {p.1} ∩ (X_other run s₀) ⁻¹' {p.2}) := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hd₁, ho₁⟩ ⟨hd₂, ho₂⟩
    apply hne
    exact Prod.ext (hd₁.symm.trans hd₂) (ho₁.symm.trans ho₂)
  have hmeas1 : ∀ p ∈ S₁, MeasurableSet ((X_D run) ⁻¹' {p.1} ∩ (X_other run s₀) ⁻¹' {p.2}) :=
    fun p _ => (measurable_X_D run (MeasurableSet.of_discrete)).inter
      (measurable_X_other run s₀ (MeasurableSet.of_discrete))
  have hE1_inter : ((fun ω => (X_D run ω, X_other run s₀ ω)) ⁻¹' E₁) ∩ ((X_S run s₀) ⁻¹' E₂) =
      ⋃ p ∈ S₁, (((X_D run) ⁻¹' {p.1} ∩ (X_other run s₀) ⁻¹' {p.2}) ∩ (X_S run s₀) ⁻¹' E₂) := by
    rw [hE1_eq, Set.iUnion₂_inter]
  have hdisj2 : Set.PairwiseDisjoint (S₁ : Set α)
      (fun p => ((X_D run) ⁻¹' {p.1} ∩ (X_other run s₀) ⁻¹' {p.2}) ∩ (X_S run s₀) ⁻¹' E₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    exact (hdisj1 hp₁ hp₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas2 : ∀ p ∈ S₁,
      MeasurableSet (((X_D run) ⁻¹' {p.1} ∩ (X_other run s₀) ⁻¹' {p.2}) ∩ (X_S run s₀) ⁻¹' E₂) :=
    fun p hp => (hmeas1 p hp).inter (measurable_X_S run s₀ (MeasurableSet.of_discrete))
  rw [hE1_inter, measure_biUnion_finset hdisj2 hmeas2,
      hE1_eq, measure_biUnion_finset hdisj1 hmeas1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => hpoint p.1 p.2

omit [MeasurableSingletonClass J] in
lemma measureReal_Psi (k : Fin K) (t q : Fin T) :
    P.real (run.Psi k t q) = I.chain.prob (I.chain.reach k t q) := by
  let S : Finset (Fin K → Fin T) := Finset.univ.filter (I.chain.reach k t q)
  have hEq : run.Psi k t q = ⋃ d ∈ S, {ω | ∀ m, run.D m ω = d m} := by
    ext ω
    simp only [PolicyRun.Psi, Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter,
      Finset.mem_univ, true_and, DemandChain.reach, PolicyRun.Dprev]
    constructor
    · intro h
      refine ⟨fun m => run.D m ω, h, fun m => rfl⟩
    · rintro ⟨d, hd, hEq⟩
      rw [hEq k, funext hEq]
      exact hd
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin K → Fin T))
      (fun d => {ω | ∀ m, run.D m ω = d m}) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (funext fun m => (h1 m).symm.trans (h2 m))
  have hmeas : ∀ d ∈ S, MeasurableSet {ω | ∀ m, run.D m ω = d m} := fun d _ => by
    have : {ω | ∀ m, run.D m ω = d m} = (X_D run) ⁻¹' {d} := by ext ω; simp [X_D, funext_iff]
    rw [this]
    exact measurable_X_D run (MeasurableSet.of_discrete)
  rw [hEq, measureReal_biUnion_finset hdisj hmeas]
  unfold DemandChain.prob
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : I.chain.reach k t q d
  · simp [hd, run.law_D d]
  · simp [hd]

omit [MeasurableSingletonClass J] in
lemma psi_inter_G_preimage (k : Fin K) (t q : Fin T) (j : J) :
    ∃ E₁ : Set ((Fin K → Fin T) × ({s : Fin K × Fin T // s ≠ (k, t)} → J × (J → Fin T → Bool))),
      run.Psi k t q ∩ {ω | run.G k t j ω} = (fun ω => (X_D run ω, X_other run (k, t) ω)) ⁻¹' E₁ := by
  let extSl : ({s : Fin K × Fin T // s ≠ (k, t)} → J × (J → Fin T → Bool)) →
      (Fin K × Fin T → J × (J → Fin T → Bool)) :=
    fun o s => if h : s = (k, t) then (j, fun _ _ => false) else o ⟨s, h⟩
  refine ⟨{p | I.chain.reach k t q p.1 ∧
    I.Servable (detRem I p.1 (extSl p.2) ((k : ℕ) * T + (t : ℕ))) j}, ?_⟩
  ext ω
  simp only [Set.mem_inter_iff, PolicyRun.Psi, Set.mem_ofPred_eq, PolicyRun.G, Set.mem_preimage,
    DemandChain.reach, PolicyRun.Dprev]
  have hdet := detRem_eq_rem I run ω ((k : ℕ) * T + (t : ℕ))
  rw [← hdet]
  have hcongr := detRem_congr_lt I (fun m => run.D m ω)
    (fun s => (run.req s.1 s.2 ω, fun j' q' => run.will s.1 s.2 j' q' ω))
    (extSl (X_other run (k, t) ω)) ((k : ℕ) * T + (t : ℕ))
    (fun s hs => by
      have hne : s ≠ (k, t) := by
        intro heq; subst heq; exact lt_irrefl _ hs
      simp [extSl, hne, X_other, X_S])
  rw [hcongr]
  rfl

lemma measurableSet_psi_inter_G (k : Fin K) (t q : Fin T) (j : J) :
    MeasurableSet (run.Psi k t q ∩ {ω | run.G k t j ω}) := by
  have : DiscreteMeasurableSpace J := discrete_J
  obtain ⟨E₁, hE₁⟩ := psi_inter_G_preimage run k t q j
  rw [hE₁]
  exact ((measurable_X_D run).prodMk (measurable_X_other run (k, t))) (MeasurableSet.of_discrete)

lemma measureReal_term (hx : I.Feasible x) (k : Fin K) (t q : Fin T) (j : J) :
    P.real ((run.Psi k t q ∩ {ω | run.G k t j ω}) ∩
      ({ω | run.req k t ω = j} ∩ {ω | run.will k t j q ω = true})) =
    I.chain.prob (I.chain.reach k t q) *
      (ProbabilityTheory.cond P (run.Psi k t q)).real {ω | run.G k t j ω} * (γ * x k j t q) := by
  have : DiscreteMeasurableSpace J := discrete_J
  obtain ⟨E₁, hE₁⟩ := psi_inter_G_preimage run k t q j
  let E₂ : Set (J × (J → Fin T → Bool)) := {p | p.1 = j ∧ p.2 j q = true}
  have hE₂ : {ω | run.req k t ω = j} ∩ {ω | run.will k t j q ω = true} =
      (X_S run (k, t)) ⁻¹' E₂ := by
    ext ω; simp [E₂, X_S]
  have h1 : P.real ((run.Psi k t q ∩ {ω | run.G k t j ω}) ∩
      ({ω | run.req k t ω = j} ∩ {ω | run.will k t j q ω = true})) =
      P.real (run.Psi k t q ∩ {ω | run.G k t j ω}) *
      P.real ({ω | run.req k t ω = j} ∩ {ω | run.will k t j q ω = true}) := by
    rw [hE₁, hE₂]
    unfold Measure.real
    rw [indep_D_other_slice run (k, t) E₁ E₂, ENNReal.toReal_mul]
  have h2 : P.real ({ω | run.req k t ω = j} ∩ {ω | run.will k t j q ω = true}) =
      P.real {ω | run.req k t ω = j} * P.real {ω | run.will k t j q ω = true} := by
    have hpre1 : {ω | run.req k t ω = j} = (run.req k t) ⁻¹' {j} := rfl
    have hpre2 : {ω | run.will k t j q ω = true} =
        (fun ω j' q' => run.will k t j' q' ω) ⁻¹' {w | w j q = true} := rfl
    rw [hpre1, hpre2]
    unfold Measure.real
    rw [(run.indep_req_will k t).measure_inter_preimage_eq_mul _ _
      (MeasurableSet.of_discrete) (MeasurableSet.of_discrete), ENNReal.toReal_mul]
  have h3 : P.real {ω | run.req k t ω = j} * P.real {ω | run.will k t j q ω = true} =
      γ * x k j t q := by
    rw [run.law_req, run.law_will]
    by_cases hlam : I.lam k t j = 0
    · have hx0 : x k j t q = 0 := le_antisymm (hlam ▸ hx.le_lam k j t q) (hx.nonneg k j t q)
      simp [hlam, hx0]
    · field_simp [hlam]
  have h4 : P.real (run.Psi k t q ∩ {ω | run.G k t j ω}) =
      I.chain.prob (I.chain.reach k t q) *
        (ProbabilityTheory.cond P (run.Psi k t q)).real {ω | run.G k t j ω} := by
    rw [← measureReal_Psi run k t q]
    have hmeas_psi : MeasurableSet (run.Psi k t q) := by
      have : run.Psi k t q = (X_D run) ⁻¹' {d | I.chain.reach k t q d} := by
        ext ω; rfl
      rw [this]
      exact measurable_X_D run (MeasurableSet.of_discrete)
    simp only [Measure.real]
    rw [ProbabilityTheory.cond_apply hmeas_psi, ENNReal.toReal_mul, ENNReal.toReal_inv]
    by_cases hpsi : P (run.Psi k t q) = 0
    · have hsub : P (run.Psi k t q ∩ {ω | run.G k t j ω}) = 0 :=
        measure_mono_null Set.inter_subset_left hpsi
      simp [hpsi, hsub]
    · have hfin : P (run.Psi k t q) ≠ ⊤ := measure_ne_top P _
      have hpos : (P (run.Psi k t q)).toReal ≠ 0 :=
        (ENNReal.toReal_ne_zero.mpr ⟨hpsi, hfin⟩)
      rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  rw [h1, h2, h3, h4]

end MeasureHelpers

end Display3Aux

theorem solution {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {K T : ℕ} {I : Instance R J K T} {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ} (hx : I.Feasible x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I γ x P) :
    run.APX = ∑ k, ∑ t, ∑ j, ∑ q,
      I.f j * I.chain.prob (I.chain.reach k t q) *
        (ProbabilityTheory.cond P (run.Psi k t q)).real {ω | run.G k t j ω} * (γ * x k j t q) := by
  have : DiscreteMeasurableSpace J := Display3Aux.discrete_J
  let E : Fin K → Fin T → J → Fin T → Set Ω := fun k t j q =>
    (run.Psi k t q ∩ {ω | run.G k t j ω}) ∩
      ({ω | run.req k t ω = j} ∩ {ω | run.will k t j q ω = true})
  have hmeasE : ∀ k t j q, MeasurableSet (E k t j q) := fun k t j q =>
    (Display3Aux.measurableSet_psi_inter_G run k t q j).inter
      ((run.measurable_req k t (MeasurableSet.of_discrete (s := {j}))).inter
        (run.measurable_will k t j q (MeasurableSet.of_discrete (s := {true}))))
  have hrev : ∀ ω, run.revenue ω =
      ∑ k, ∑ t, ∑ j, ∑ q, (E k t j q).indicator (fun _ => I.f j) ω := by
    intro ω
    unfold PolicyRun.revenue
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (run.Dprev k ω)]
    · by_cases h : t ≤ run.D k ω ∧ run.req k t ω = j ∧
          run.will k t j (run.Dprev k ω) ω = true ∧ run.G k t j ω
      · rw [if_pos h, Set.indicator_of_mem]
        exact ⟨⟨⟨h.1, rfl⟩, h.2.2.2⟩, ⟨h.2.1, h.2.2.1⟩⟩
      · rw [if_neg h, Set.indicator_of_notMem]
        rintro ⟨⟨⟨h1, _⟩, h4⟩, ⟨h2, h3⟩⟩
        exact h ⟨h1, h2, h3, h4⟩
    · intro q _ hq
      rw [Set.indicator_of_notMem]
      rintro ⟨⟨⟨_, hprev⟩, _⟩, _⟩
      exact hq hprev.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold PolicyRun.APX
  simp_rw [hrev]
  have hint : ∀ k t j q, Integrable ((E k t j q).indicator (fun _ => I.f j)) P := fun k t j q =>
    (integrable_const (I.f j)).indicator (hmeasE k t j q)
  rw [integral_finsetSum _ (fun k _ =>
    integrable_finsetSum _ fun t _ =>
    integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun q _ => hint k t j q)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun t _ =>
    integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun q _ => hint k t j q)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ (fun j _ =>
    integrable_finsetSum _ fun q _ => hint k t j q)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun q _ => hint k t j q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_indicator_const _ (hmeasE k t j q), smul_eq_mul,
    Display3Aux.measureReal_term run hx k t q j]
  ring
