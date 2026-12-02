-- Prove2me | solution 1 for QueueBandit.LateLower.lemma_21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:02:54.737999+00:00
-- url     : https://prove2.me/submissions/06c54af8-0357-4869-b24c-0fbafbaad49b

import Mathlib
import Definitions.hex_b8.hex_57.Def_QueueBandit_LateLower_Instance
import Definitions.hex_38.hex_5d.Def_QueueBandit_LateLower_Dynamics

open QueueBandit.LateLower MeasureTheory ProbabilityTheory

namespace QBL21
variable {U K : ℕ}

/-- Replace coordinate `s` of a seed sequence by a fresh seed. -/
noncomputable def upd (s : ℕ) (p : (ℕ → Seed U K) × Seed U K) : ℕ → Seed U K :=
  Function.update p.1 s p.2

lemma measurable_upd (s : ℕ) : Measurable (upd (U := U) (K := K) s) := by
  rw [measurable_pi_iff]
  intro i
  by_cases h : i = s
  · subst h; simp only [upd, Function.update_self]; exact measurable_snd
  · simp only [upd, Function.update_of_ne h]; exact (measurable_pi_apply i).comp measurable_fst

lemma upd_mp (s : ℕ) : MeasurePreserving (upd (U := U) (K := K) s)
    ((seedMeasure U K).prod (seedLaw U K)) (seedMeasure U K) := by
  refine ⟨measurable_upd s, ?_⟩
  unfold seedMeasure
  apply Measure.eq_infinitePi
  intro I t ht
  classical
  rw [Measure.map_apply (measurable_upd s) (MeasurableSet.pi I.countable_toSet fun i _ => ht i)]
  set T' : ℕ → Set (Seed U K) := fun i => if i = s then Set.univ else t i with hT'
  have hset : upd s ⁻¹' (Set.pi (↑I) t) =
      (Set.pi (↑I) T') ×ˢ (if s ∈ I then t s else Set.univ) := by
    ext ⟨ω, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, upd, hT']
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · by_cases his : i = s
        · simp [his]
        · have := h i hi; rw [Function.update_of_ne his] at this; simp [his, this]
      · split_ifs with hs
        · have := h s hs; rwa [Function.update_self] at this
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases his : i = s
      · subst his; rw [Function.update_self]; simpa [hi] using h2
      · rw [Function.update_of_ne his]; simpa [his] using h1 i hi
  rw [hset, Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ => seedLaw U K) (fun i _ => by
    simp only [hT']; split_ifs; exacts [MeasurableSet.univ, ht i])]
  by_cases hs : s ∈ I
  · rw [if_pos hs, ← Finset.mul_prod_erase I _ hs, ← Finset.mul_prod_erase I (fun i => seedLaw U K (t i)) hs]
    simp only [hT', if_pos rfl, measure_univ, one_mul]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  · rw [if_neg hs, measure_univ, mul_one]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [hT']; rw [if_neg (fun h : i = s => hs (h ▸ hi))]

/-- The system-level replacement map `((q, ω), x) ↦ (q, update ω s x)`. -/
noncomputable def updS (s : ℕ) (p : ((Fin U → ℕ) × (ℕ → Seed U K)) × Seed U K) :
    (Fin U → ℕ) × (ℕ → Seed U K) :=
  (p.1.1, upd s (p.1.2, p.2))

lemma updS_mp (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (s : ℕ) :
    MeasurePreserving (updS (U := U) (K := K) s)
      ((sysMeasure (K := K) ν).prod (seedLaw U K)) (sysMeasure (K := K) ν) := by
  unfold sysMeasure
  have h1 := measurePreserving_prodAssoc ν (seedMeasure U K) (seedLaw U K)
  have h2 := (MeasurePreserving.id ν).prod (upd_mp (U := U) (K := K) s)
  have := h2.comp h1
  convert this using 1
  funext p; rfl

instance sys_prob (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sysMeasure (K := K) ν) := by
  unfold sysMeasure; infer_instance

/-- Integrating out a fresh seed. -/
lemma integral_fresh (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (s : ℕ)
    (Γ : (Fin U → ℕ) × (ℕ → Seed U K) → Seed U K → ℝ)
    (hm : Measurable (Function.uncurry Γ)) (C : ℝ) (hb : ∀ z x, |Γ z x| ≤ C)
    (hinv : ∀ z x y, Γ (z.1, Function.update z.2 s y) x = Γ z x) :
    ∫ z, Γ z (z.2 s) ∂(sysMeasure (K := K) ν) =
      ∫ z, (∫ x, Γ z x ∂(seedLaw U K)) ∂(sysMeasure (K := K) ν) := by
  have hmp := updS_mp (K := K) ν s
  have hG : Measurable (fun z : (Fin U → ℕ) × (ℕ → Seed U K) => Γ z (z.2 s)) := by
    have : (fun z : (Fin U → ℕ) × (ℕ → Seed U K) => Γ z (z.2 s)) =
        Function.uncurry Γ ∘ (fun z => (z, z.2 s)) := rfl
    rw [this]
    exact hm.comp (measurable_id.prodMk ((measurable_pi_apply s).comp measurable_snd))
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hG.aestronglyMeasurable)]
  have hpt : ∀ p : ((Fin U → ℕ) × (ℕ → Seed U K)) × Seed U K,
      Γ (updS s p) ((updS s p).2 s) = Γ p.1 p.2 := by
    rintro ⟨⟨q, ω⟩, x⟩
    simp only [updS, upd, Function.update_self]
    exact hinv (q, ω) x x
  simp_rw [hpt]
  have hint : Integrable (Function.uncurry Γ) ((sysMeasure (K := K) ν).prod (seedLaw U K)) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb p.1 p.2)
  exact integral_prod (Function.uncurry Γ) hint

/-! ## Coin flips from uniform seeds -/

lemma one_coin {α : Type*} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    (S : Set α) [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (ψ : ℕ → ℝ) :
    ∫ x, ψ (if x ∈ S then 1 else 0) ∂m = (1 - m.real S) * ψ 0 + m.real S * ψ 1 := by
  have hpt : ∀ x, ψ (if x ∈ S then 1 else 0) = ψ 0 + (ψ 1 - ψ 0) * S.indicator 1 x := by
    intro x
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [hpt]
  have hi : Integrable (fun x => (ψ 1 - ψ 0) * S.indicator (1 : α → ℝ) x) m :=
    ((integrable_indicator_iff hS).2 (integrable_const (1 : ℝ)).integrableOn).const_mul _
  rw [integral_add (integrable_const _) hi, integral_const, integral_const_mul,
    integral_indicator_one hS]
  simp; ring

lemma one_coin' {α : Type*} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    (q : α → Prop) [DecidablePred q] (hq : MeasurableSet {x | q x}) (ψ : ℕ → ℝ) :
    ∫ x, ψ (if q x then 1 else 0) ∂m = (1 - m.real {x | q x}) * ψ 0 + m.real {x | q x} * ψ 1 := by
  have := one_coin m {x | q x} hq ψ
  simpa using this

lemma vol_I_le (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (volume : Measure unitInterval) {y : unitInterval | (y : ℝ) ≤ c} = ENNReal.ofReal c := by
  have : {y : unitInterval | (y : ℝ) ≤ c} = Set.Iic ⟨c, hc0, hc1⟩ := by
    ext y; simp [← Subtype.coe_le_coe]
  rw [this, unitInterval.volume_Iic]

lemma measurableSet_I_le {β : Type*} [MeasurableSpace β] (g : β → unitInterval) (hg : Measurable g)
    (c : ℝ) : MeasurableSet {y : β | ((g y : unitInterval) : ℝ) ≤ c} :=
  measurableSet_le (measurable_subtype_coe.comp hg) measurable_const

/-- The arrival set of queue `u` in a seed. -/
def arrSet (lam : Fin U → ℝ) (u : Fin U) : Set (Seed U K) := {x | ((x.1 u : unitInterval) : ℝ) ≤ lam u}

/-- The service set of link `(u, k)` in a seed. -/
def offSet (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K) : Set (Seed U K) :=
  {x | ((x.2.1 u k : unitInterval) : ℝ) ≤ mu u k}

lemma measurableSet_arrSet (lam : Fin U → ℝ) (u : Fin U) :
    MeasurableSet (arrSet (K := K) lam u) :=
  measurableSet_I_le _ ((measurable_pi_apply u).comp measurable_fst) _

lemma measurableSet_offSet (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K) :
    MeasurableSet (offSet mu u k) :=
  measurableSet_I_le _ ((measurable_pi_apply k).comp ((measurable_pi_apply u).comp
    (measurable_fst.comp measurable_snd))) _

lemma vol_pi_eval {ι β : Type*} [Fintype ι] [MeasureSpace β]
    [IsProbabilityMeasure (volume : Measure β)] (i : ι) (B : Set β) (hB : MeasurableSet B) :
    (volume : Measure (ι → β)) {f | f i ∈ B} = volume B := by
  rw [volume_pi]
  exact (measurePreserving_eval (fun _ : ι => (volume : Measure β)) i).measure_preimage
    hB.nullMeasurableSet

lemma seedLaw_arrSet (lam : Fin U → ℝ) (u : Fin U) (h0 : 0 ≤ lam u) (h1 : lam u ≤ 1) :
    (seedLaw U K).real (arrSet lam u) = lam u := by
  have hset : arrSet (K := K) lam u =
      {f : Fin U → unitInterval | f u ∈ {y : unitInterval | (y : ℝ) ≤ lam u}} ×ˢ Set.univ := by
    ext x; simp [arrSet]
  rw [measureReal_def, hset]
  unfold seedLaw
  rw [show (volume : Measure (Seed U K)) = (volume : Measure (Fin U → unitInterval)).prod volume
    from rfl, Measure.prod_prod, measure_univ, mul_one,
    vol_pi_eval u {y : unitInterval | (y : ℝ) ≤ lam u}
      (measurableSet_le measurable_subtype_coe measurable_const), vol_I_le _ h0 h1,
    ENNReal.toReal_ofReal h0]

lemma seedLaw_offSet (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K) (h0 : 0 ≤ mu u k)
    (h1 : mu u k ≤ 1) : (seedLaw U K).real (offSet mu u k) = mu u k := by
  have hset : offSet mu u k = (Set.univ : Set (Fin U → unitInterval)) ×ˢ
      ({g : Fin U → Fin K → unitInterval | g u ∈ {f : Fin K → unitInterval |
        f k ∈ {y : unitInterval | (y : ℝ) ≤ mu u k}}} ×ˢ (Set.univ : Set unitInterval)) := by
    ext x; simp [offSet]
  rw [measureReal_def, hset]
  unfold seedLaw
  rw [show (volume : Measure (Seed U K)) = (volume : Measure (Fin U → unitInterval)).prod
    ((volume : Measure (Fin U → Fin K → unitInterval)).prod volume) from rfl,
    Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one,
    vol_pi_eval u {f : Fin K → unitInterval | f k ∈ {y : unitInterval | (y : ℝ) ≤ mu u k}}
      (measurableSet_I_le (fun f : Fin K → unitInterval => f k) (measurable_pi_apply k) _),
    vol_pi_eval k {y : unitInterval | (y : ℝ) ≤ mu u k}
      (measurableSet_le measurable_subtype_coe measurable_const), vol_I_le _ h0 h1,
    ENNReal.toReal_ofReal h0]

/-! ## Measurability of the schedule (as in the Corollary 20 reduction) -/

lemma meas_seed_coord (s : ℕ) : Measurable (fun ω : ℕ → Seed U K => ω s) := measurable_pi_apply s

lemma meas_offered_set (mu : Fin U → Fin K → ℝ) (s : ℕ) (u : Fin U) (k : Fin K) :
    MeasurableSet {ω : ℕ → Seed U K | offered mu ω s u k = 1} := by
  have : {ω : ℕ → Seed U K | offered mu ω s u k = 1} =
      (fun ω : ℕ → Seed U K => (((ω s).2.1 u k : unitInterval) : ℝ)) ⁻¹' Set.Iic (mu u k) := by
    ext ω; simp only [offered, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iic]
    split_ifs with h <;> simp [h]
  rw [this]
  apply measurableSet_Iic.preimage
  exact measurable_subtype_coe.comp ((measurable_pi_apply k).comp
    ((measurable_pi_apply u).comp (measurable_fst.comp (measurable_snd.comp (meas_seed_coord s)))))

lemma meas_act_set (π : Policy U K) (n : ℕ) (h : History U K n) (m : Matching U K) (s : ℕ) :
    MeasurableSet {ω : ℕ → Seed U K | π.act n h (ω s).2.2 = m} :=
  (π.measurableSet_act n h m).preimage (measurable_snd.comp (measurable_snd.comp (meas_seed_coord s)))

lemma hist_fiber (π : Policy U K) (mu : Fin U → Fin K → ℝ) :
    ∀ (n : ℕ) (h : History U K n), MeasurableSet {ω : ℕ → Seed U K | hist π mu ω n = h}
  | 0, h => by
    have : {ω : ℕ → Seed U K | hist π mu ω 0 = h} = Set.univ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      funext i; exact i.elim0
    rw [this]; exact MeasurableSet.univ
  | n + 1, h => by
    have hset : {ω : ℕ → Seed U K | hist π mu ω (n + 1) = h} =
        {ω | hist π mu ω n = Fin.init h} ∩ ({ω | π.act n (Fin.init h) (ω (n + 1)).2.2 =
          (h (Fin.last n)).1} ∩ ⋂ u : Fin U, {ω | decide (offered mu ω (n + 1) u
            ((h (Fin.last n)).1 u) = 1) = (h (Fin.last n)).2 u}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hh
        subst hh
        simp only [hist, Fin.init_snoc, Fin.snoc_last, and_self, implies_true]
      · rintro ⟨h1, h2, h3⟩
        simp only [hist]
        rw [h1]
        conv_rhs => rw [← Fin.snoc_init_self h]
        congr 1
        rw [h2]
        exact Prod.ext rfl (funext fun u => h3 u)
    rw [hset]
    refine (hist_fiber π mu n _).inter ((meas_act_set π n _ _ _).inter ?_)
    refine MeasurableSet.iInter fun u => ?_
    cases hb : (h (Fin.last n)).2 u
    · have : {ω : ℕ → Seed U K | decide (offered mu ω (n + 1) u ((h (Fin.last n)).1 u) = 1) =
          false} = {ω | offered mu ω (n + 1) u ((h (Fin.last n)).1 u) = 1}ᶜ := by
        ext ω; simp
      rw [this]; exact (meas_offered_set mu _ _ _).compl
    · have : {ω : ℕ → Seed U K | decide (offered mu ω (n + 1) u ((h (Fin.last n)).1 u) = 1) =
          true} = {ω | offered mu ω (n + 1) u ((h (Fin.last n)).1 u) = 1} := by
        ext ω; simp
      rw [this]; exact meas_offered_set mu _ _ _

lemma sched_fiber (π : Policy U K) (mu : Fin U → Fin K → ℝ) (s : ℕ) (u : Fin U) (k : Fin K) :
    MeasurableSet {ω : ℕ → Seed U K | sched π mu ω s u = k} := by
  have : {ω : ℕ → Seed U K | sched π mu ω s u = k} =
      ⋃ h : History U K (s - 1), ⋃ m ∈ {m : Matching U K | m u = k},
        ({ω | hist π mu ω (s - 1) = h} ∩ {ω | π.act (s - 1) h (ω s).2.2 = m}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, sched]
    constructor
    · intro hk; exact ⟨_, _, hk, rfl, rfl⟩
    · rintro ⟨h, m, hm, rfl, rfl⟩; exact hm
  rw [this]
  refine MeasurableSet.iUnion fun h => ?_
  refine MeasurableSet.biUnion (Set.to_countable _) fun m _ => ?_
  exact (hist_fiber π mu _ h).inter (meas_act_set π _ h m s)

lemma count_eq (π : Policy U K) (mu : Fin U → Fin K → ℝ) (ω : ℕ → Seed U K) (u : Fin U)
    (k : Fin K) (t : ℕ) :
    count π mu ω u k t = ∑ s ∈ Finset.Icc 1 t, if sched π mu ω s u = k then 1 else 0 := by
  unfold count
  rw [Finset.card_filter]

lemma count_integrable (π : Policy U K) (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K)
    (t : ℕ) : Integrable (fun ω => (count π mu ω u k t : ℝ)) (seedMeasure U K) := by
  have hmeas : Measurable (fun ω => (count π mu ω u k t : ℝ)) := by
    simp_rw [count_eq, Nat.cast_sum]
    refine Finset.measurable_sum _ fun s _ => ?_
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Measurable.ite (sched_fiber π mu s u k) measurable_const measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable (t : ℝ) (Filter.Eventually.of_forall ?_)
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have : count π mu ω u k t ≤ t := by
    unfold count
    calc _ ≤ (Finset.Icc 1 t).card := Finset.card_filter_le _ _
      _ = t := by simp
  exact_mod_cast this

lemma meas_count (π : Policy U K) (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K)
    (t : ℕ) : Measurable (fun ω => (count π mu ω u k t : ℝ)) := by
  simp_rw [count_eq, Nat.cast_sum]
  refine Finset.measurable_sum _ fun s _ => ?_
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Measurable.ite (sched_fiber π mu s u k) measurable_const measurable_const

lemma expCount_nonneg (π : Policy U K) (mu : Fin U → Fin K → ℝ) (u : Fin U)
    (k : Fin K) (t : ℕ) : 0 ≤ expCount π mu u k t :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

/-! ## Bounded measurable integrands -/

lemma int_of_bdd {α : Type*} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m]
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

lemma int_ind_eq {α : Type*} [MeasurableSpace α] (m : Measure α) (S : Set α)
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    ∫ x, (if x ∈ S then (1 : ℝ) else 0) ∂m = m.real S := by
  have : (fun x => if x ∈ S then (1 : ℝ) else 0) = S.indicator 1 := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [this, integral_indicator_one hS]

lemma int_ind_eq' {α : Type*} [MeasurableSpace α] (m : Measure α) (q : α → Prop)
    [DecidablePred q] (hq : MeasurableSet {x | q x}) :
    ∫ x, (if q x then (1 : ℝ) else 0) ∂m = m.real {x | q x} := by
  have : (fun x => if q x then (1 : ℝ) else 0) = {x | q x}.indicator 1 := by
    ext x; by_cases hx : q x <;> simp [hx]
  rw [this, integral_indicator_one hq]

/-! ## Two independent coins in one seed -/

/-- Arrival indicator of queue `u` in a seed. -/
noncomputable def aS (lam : Fin U → ℝ) (u : Fin U) (x : Seed U K) : ℕ :=
  if ((x.1 u : unitInterval) : ℝ) ≤ lam u then 1 else 0

/-- Service indicator of link `(u, k)` in a seed. -/
noncomputable def bS (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K) (x : Seed U K) : ℕ :=
  if ((x.2.1 u k : unitInterval) : ℝ) ≤ mu u k then 1 else 0

lemma aS_le (lam : Fin U → ℝ) (u : Fin U) (x : Seed U K) : aS lam u x ≤ 1 := by
  unfold aS; split_ifs <;> omega

lemma bS_le (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K) (x : Seed U K) : bS mu u k x ≤ 1 := by
  unfold bS; split_ifs <;> omega

lemma meas_aS (lam : Fin U → ℝ) (u : Fin U) : Measurable (aS (K := K) lam u) := by
  unfold aS; exact Measurable.ite (measurableSet_arrSet lam u) measurable_const measurable_const

lemma meas_bS (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K) : Measurable (bS mu u k) := by
  unfold bS; exact Measurable.ite (measurableSet_offSet mu u k) measurable_const measurable_const

lemma arrival_eq (lam : Fin U → ℝ) (ω : ℕ → Seed U K) (t : ℕ) (u : Fin U) :
    arrival lam ω t u = aS lam u (ω t) := rfl

lemma offered_eq (mu : Fin U → Fin K → ℝ) (ω : ℕ → Seed U K) (t : ℕ) (u : Fin U) (k : Fin K) :
    offered mu ω t u k = bS mu u k (ω t) := rfl

lemma seed_split (F : (Fin U → unitInterval) → ℝ) (H : ((Fin U → Fin K → unitInterval) × unitInterval) → ℝ) :
    ∫ x, F x.1 * H x.2 ∂(seedLaw U K) = (∫ y, F y) * ∫ y, H y := by
  unfold seedLaw
  exact integral_prod_mul (μ := (volume : Measure (Fin U → unitInterval))) F H

lemma volA (lam : Fin U → ℝ) (u : Fin U) (h0 : 0 ≤ lam u) (h1 : lam u ≤ 1) :
    (volume : Measure (Fin U → unitInterval)).real {f | ((f u : unitInterval) : ℝ) ≤ lam u} = lam u := by
  rw [measureReal_def, show {f : Fin U → unitInterval | ((f u : unitInterval) : ℝ) ≤ lam u} =
      {f | f u ∈ {y : unitInterval | (y : ℝ) ≤ lam u}} from rfl,
    vol_pi_eval u {y : unitInterval | (y : ℝ) ≤ lam u}
      (measurableSet_le measurable_subtype_coe measurable_const), vol_I_le _ h0 h1,
    ENNReal.toReal_ofReal h0]

lemma volB (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K) (h0 : 0 ≤ mu u k) (h1 : mu u k ≤ 1) :
    (volume : Measure ((Fin U → Fin K → unitInterval) × unitInterval)).real
      {y | ((y.1 u k : unitInterval) : ℝ) ≤ mu u k} = mu u k := by
  have hset : {y : (Fin U → Fin K → unitInterval) × unitInterval | ((y.1 u k : unitInterval) : ℝ) ≤ mu u k} =
      {g : Fin U → Fin K → unitInterval | g u ∈ {f : Fin K → unitInterval |
        f k ∈ {y : unitInterval | (y : ℝ) ≤ mu u k}}} ×ˢ (Set.univ : Set unitInterval) := by
    ext x; simp
  rw [measureReal_def, hset]
  rw [show (volume : Measure ((Fin U → Fin K → unitInterval) × unitInterval)) =
    (volume : Measure (Fin U → Fin K → unitInterval)).prod volume from rfl,
    Measure.prod_prod, measure_univ, mul_one,
    vol_pi_eval u {f : Fin K → unitInterval | f k ∈ {y : unitInterval | (y : ℝ) ≤ mu u k}}
      (measurableSet_I_le (fun f : Fin K → unitInterval => f k) (measurable_pi_apply k) _),
    vol_pi_eval k {y : unitInterval | (y : ℝ) ≤ mu u k}
      (measurableSet_le measurable_subtype_coe measurable_const), vol_I_le _ h0 h1,
    ENNReal.toReal_ofReal h0]

lemma two_coin (lam : Fin U → ℝ) (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K)
    (ha0 : 0 ≤ lam u) (ha1 : lam u ≤ 1) (hb0 : 0 ≤ mu u k) (hb1 : mu u k ≤ 1)
    (φ : ℕ → ℕ → ℝ) :
    ∫ x, φ (aS lam u x) (bS mu u k x) ∂(seedLaw U K) =
      (1 - lam u) * ((1 - mu u k) * φ 0 0 + mu u k * φ 0 1) +
        lam u * ((1 - mu u k) * φ 1 0 + mu u k * φ 1 1) := by
  have hAm : MeasurableSet {f : Fin U → unitInterval | ((f u : unitInterval) : ℝ) ≤ lam u} :=
    measurableSet_I_le _ (measurable_pi_apply u) _
  have hBm : MeasurableSet {y : (Fin U → Fin K → unitInterval) × unitInterval |
      ((y.1 u k : unitInterval) : ℝ) ≤ mu u k} :=
    measurableSet_I_le _ ((measurable_pi_apply k).comp ((measurable_pi_apply u).comp measurable_fst)) _
  unfold seedLaw
  rw [show (volume : Measure (Seed U K)) = (volume : Measure (Fin U → unitInterval)).prod volume
    from rfl]
  have hmeas : Measurable (fun p : (Fin U → unitInterval) × ((Fin U → Fin K → unitInterval) × unitInterval) =>
        φ (aS lam u p) (bS mu u k p)) :=
    (measurable_of_countable (fun q : ℕ × ℕ => φ q.1 q.2)).comp ((meas_aS lam u).prodMk (meas_bS mu u k))
  rw [integral_prod _ (int_of_bdd _ _ hmeas (|φ 0 0| + |φ 0 1| + |φ 1 0| + |φ 1 1|) (by
    intro p; unfold aS bS
    split_ifs <;> linarith [abs_nonneg (φ 0 0), abs_nonneg (φ 0 1),
      abs_nonneg (φ 1 0), abs_nonneg (φ 1 1)]))]
  unfold aS bS
  dsimp only
  have h1 : ∀ x : Fin U → unitInterval,
      ∫ y : (Fin U → Fin K → unitInterval) × unitInterval,
        φ (if ((x u : unitInterval) : ℝ) ≤ lam u then 1 else 0)
          (if ((y.1 u k : unitInterval) : ℝ) ≤ mu u k then 1 else 0) =
      (1 - mu u k) * φ (if ((x u : unitInterval) : ℝ) ≤ lam u then 1 else 0) 0 +
        mu u k * φ (if ((x u : unitInterval) : ℝ) ≤ lam u then 1 else 0) 1 := by
    intro x
    rw [one_coin' volume (fun y : (Fin U → Fin K → unitInterval) × unitInterval =>
      ((y.1 u k : unitInterval) : ℝ) ≤ mu u k) hBm, volB mu u k hb0 hb1]
  simp_rw [h1]
  have h2 := one_coin' (volume : Measure (Fin U → unitInterval))
    (fun f : Fin U → unitInterval => ((f u : unitInterval) : ℝ) ≤ lam u) hAm
    (fun i => (1 - mu u k) * φ i 0 + mu u k * φ i 1)
  try dsimp only at h2
  rw [h2, volA lam u ha0 ha1]

lemma volC (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K) (h0 : 0 ≤ mu u k) (h1 : mu u k ≤ 1) :
    (volume : Measure (Fin U → Fin K → unitInterval)).real
      {g | ((g u k : unitInterval) : ℝ) ≤ mu u k} = mu u k := by
  rw [measureReal_def, show {g : Fin U → Fin K → unitInterval | ((g u k : unitInterval) : ℝ) ≤ mu u k} =
      {g | g u ∈ {f : Fin K → unitInterval | f k ∈ {y : unitInterval | (y : ℝ) ≤ mu u k}}} from rfl,
    vol_pi_eval u {f : Fin K → unitInterval | f k ∈ {y : unitInterval | (y : ℝ) ≤ mu u k}}
      (measurableSet_I_le (fun f : Fin K → unitInterval => f k) (measurable_pi_apply k) _),
    vol_pi_eval k {y : unitInterval | (y : ℝ) ≤ mu u k}
      (measurableSet_le measurable_subtype_coe measurable_const), vol_I_le _ h0 h1,
    ENNReal.toReal_ofReal h0]

/-- The service coin of link `(u, k)` is independent of the scheduler's private seed. -/
lemma serv_coin (mu : Fin U → Fin K → ℝ) (u : Fin U) (k : Fin K) (h0 : 0 ≤ mu u k)
    (h1 : mu u k ≤ 1) (g : unitInterval → ℝ) :
    ∫ x, g x.2.2 * (bS mu u k x : ℝ) ∂(seedLaw U K) = mu u k * ∫ x, g x.2.2 ∂(seedLaw U K) := by
  have e1 : (fun x : Seed U K => g x.2.2 * (bS mu u k x : ℝ)) = fun x =>
      (fun _ : Fin U → unitInterval => (1 : ℝ)) x.1 *
        (fun y : (Fin U → Fin K → unitInterval) × unitInterval =>
          (if ((y.1 u k : unitInterval) : ℝ) ≤ mu u k then (1 : ℝ) else 0) * g y.2) x.2 := by
    funext x; simp only [bS]; split_ifs <;> simp
  have e2 : (fun x : Seed U K => g x.2.2) = fun x =>
      (fun _ : Fin U → unitInterval => (1 : ℝ)) x.1 *
        (fun y : (Fin U → Fin K → unitInterval) × unitInterval => g y.2) x.2 := by
    funext x; simp
  rw [e1, e2, seed_split (fun _ : Fin U → unitInterval => (1 : ℝ))
      (fun y : (Fin U → Fin K → unitInterval) × unitInterval =>
          (if ((y.1 u k : unitInterval) : ℝ) ≤ mu u k then (1 : ℝ) else 0) * g y.2),
    seed_split (fun _ : Fin U → unitInterval => (1 : ℝ))
      (fun y : (Fin U → Fin K → unitInterval) × unitInterval => g y.2)]
  simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul]
  rw [show (volume : Measure ((Fin U → Fin K → unitInterval) × unitInterval)) =
    (volume : Measure (Fin U → Fin K → unitInterval)).prod volume from rfl]
  have h4 : ∫ y : (Fin U → Fin K → unitInterval) × unitInterval, g y.2
      ∂((volume : Measure (Fin U → Fin K → unitInterval)).prod volume) = ∫ y, g y := by
    simpa using integral_prod_mul (μ := (volume : Measure (Fin U → Fin K → unitInterval)))
      (fun _ => (1 : ℝ)) g
  rw [integral_prod_mul (fun g' : Fin U → Fin K → unitInterval =>
      (if ((g' u k : unitInterval) : ℝ) ≤ mu u k then (1 : ℝ) else 0)) g, h4]
  have h3 := one_coin' (volume : Measure (Fin U → Fin K → unitInterval))
    (fun g' : Fin U → Fin K → unitInterval => ((g' u k : unitInterval) : ℝ) ≤ mu u k)
    (measurableSet_I_le _ ((measurable_pi_apply k).comp (measurable_pi_apply u)) _)
    (fun n => (n : ℝ))
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_zero, mul_one, zero_add] at h3
  rw [h3, volC mu u k h0 h1]

/-! ## The genie queue is stationary -/

section Genie

variable (lam : Fin U → ℝ) (mu : Fin U → Fin K → ℝ) (kstar : Fin U → Fin K) (u : Fin U)

/-- `Q*_u(j)` as a function of the system state `(Q(0), ω)`. -/
noncomputable def G (j : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) : ℕ :=
  genieQueue lam mu kstar z.1 z.2 j u

lemma G_succ (j : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) : G lam mu kstar u (j + 1) z =
    G lam mu kstar u j z + aS lam u (z.2 (j + 1)) - bS mu u (kstar u) (z.2 (j + 1)) := rfl

lemma meas_G : ∀ j, Measurable (G (K := K) lam mu kstar u j)
  | 0 => (measurable_pi_apply u).comp measurable_fst
  | j + 1 => by
    have h1 : Measurable (fun z : (Fin U → ℕ) × (ℕ → Seed U K) => aS lam u (z.2 (j + 1))) :=
      (meas_aS lam u).comp ((measurable_pi_apply (j + 1)).comp measurable_snd)
    have h2 : Measurable (fun z : (Fin U → ℕ) × (ℕ → Seed U K) =>
        bS mu u (kstar u) (z.2 (j + 1))) :=
      (meas_bS mu u (kstar u)).comp ((measurable_pi_apply (j + 1)).comp measurable_snd)
    have : G (K := K) lam mu kstar u (j + 1) = (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 - p.2.2) ∘
        (fun z => (G lam mu kstar u j z, aS lam u (z.2 (j + 1)),
          bS mu u (kstar u) (z.2 (j + 1)))) := rfl
    rw [this]
    exact (measurable_of_countable _).comp ((meas_G j).prodMk (h1.prodMk h2))

lemma G_inv : ∀ (j s : ℕ), j < s → ∀ (z : (Fin U → ℕ) × (ℕ → Seed U K)) (y : Seed U K),
    G lam mu kstar u j (z.1, Function.update z.2 s y) = G lam mu kstar u j z
  | 0, _, _, _, _ => rfl
  | j + 1, s, hs, z, y => by
    rw [G_succ, G_succ, G_inv j s (by omega) z y]
    simp only [Function.update_of_ne (show j + 1 ≠ s by omega)]

lemma genie_step (hl0 : 0 ≤ lam u) (hl1 : lam u ≤ 1) (hm0 : 0 ≤ mu u (kstar u))
    (hm1 : mu u (kstar u) ≤ 1) (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (j : ℕ)
    (φ : ℕ → ℕ → ℕ → ℝ) (C : ℝ) (hC : ∀ g a b, a ≤ 1 → b ≤ 1 → |φ g a b| ≤ C) :
    ∫ z, φ (G lam mu kstar u j z) (aS lam u (z.2 (j + 1))) (bS mu u (kstar u) (z.2 (j + 1)))
        ∂(sysMeasure (K := K) ν) =
      ∫ z, ((1 - lam u) * ((1 - mu u (kstar u)) * φ (G lam mu kstar u j z) 0 0 +
          mu u (kstar u) * φ (G lam mu kstar u j z) 0 1) +
        lam u * ((1 - mu u (kstar u)) * φ (G lam mu kstar u j z) 1 0 +
          mu u (kstar u) * φ (G lam mu kstar u j z) 1 1)) ∂(sysMeasure (K := K) ν) := by
  have hm : Measurable (Function.uncurry fun (z : (Fin U → ℕ) × (ℕ → Seed U K)) (x : Seed U K) =>
      φ (G lam mu kstar u j z) (aS lam u x) (bS mu u (kstar u) x)) := by
    have : (Function.uncurry fun (z : (Fin U → ℕ) × (ℕ → Seed U K)) (x : Seed U K) =>
        φ (G lam mu kstar u j z) (aS lam u x) (bS mu u (kstar u) x)) =
        (fun t : ℕ × ℕ × ℕ => φ t.1 t.2.1 t.2.2) ∘ (fun p => (G lam mu kstar u j p.1,
          aS lam u p.2, bS mu u (kstar u) p.2)) := rfl
    rw [this]
    exact (measurable_of_countable _).comp (((meas_G lam mu kstar u j).comp measurable_fst).prodMk
      (((meas_aS lam u).comp measurable_snd).prodMk ((meas_bS mu u (kstar u)).comp measurable_snd)))
  have := integral_fresh ν (j + 1) (fun z x => φ (G lam mu kstar u j z) (aS lam u x)
    (bS mu u (kstar u) x)) hm C (fun z x => hC _ _ _ (aS_le _ _ _) (bS_le _ _ _ _))
    (fun z x y => by rw [G_inv lam mu kstar u j (j + 1) (by omega)])
  refine this.trans ?_
  congr 1; funext z
  exact two_coin lam mu u (kstar u) hl0 hl1 hm0 hm1 (φ (G lam mu kstar u j z))

lemma int_ind_G (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (j c : ℕ) :
    Integrable (fun z => if G lam mu kstar u j z = c then (1 : ℝ) else 0) (sysMeasure (K := K) ν) :=
  int_of_bdd _ _ (Measurable.ite ((meas_G lam mu kstar u j) (measurableSet_singleton c))
    measurable_const measurable_const) 1 (fun z => by split_ifs <;> simp)

lemma genie_incr_bound (g a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    |((g + a - b : ℕ) : ℝ) - g| ≤ 1 := by
  rcases Nat.lt_or_ge (g + a) b with h | h
  · have h1 : g + a - b = 0 := by omega
    have h2 : g = 0 := by omega
    rw [h1, h2]; simp
  · rw [Nat.cast_sub h, Nat.cast_add]
    have : (a : ℝ) ≤ 1 := by exact_mod_cast ha
    have : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

lemma G_sub0_bound (t : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) :
    |(G lam mu kstar u t z : ℝ) - G lam mu kstar u 0 z| ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : |(G lam mu kstar u (t + 1) z : ℝ) - G lam mu kstar u t z| ≤ 1 := by
      rw [G_succ]; exact genie_incr_bound _ _ _ (aS_le _ _ _) (bS_le _ _ _ _)
    calc |(G lam mu kstar u (t + 1) z : ℝ) - G lam mu kstar u 0 z|
        = |((G lam mu kstar u (t + 1) z : ℝ) - G lam mu kstar u t z) +
            ((G lam mu kstar u t z : ℝ) - G lam mu kstar u 0 z)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + t := by linarith
      _ = ((t + 1 : ℕ) : ℝ) := by push_cast; ring

lemma int_G_sub0 (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (t : ℕ) :
    Integrable (fun z => (G lam mu kstar u t z : ℝ) - G lam mu kstar u 0 z)
      (sysMeasure (K := K) ν) :=
  int_of_bdd _ _ ((measurable_of_countable _).comp (meas_G lam mu kstar u t) |>.sub
    ((measurable_of_countable _).comp (meas_G lam mu kstar u 0))) t
    (G_sub0_bound lam mu kstar u t)

end Genie

/-! ## The queue under the policy -/

section Pol

variable (π : Policy U K) (lam : Fin U → ℝ) (mu : Fin U → Fin K → ℝ) (u : Fin U)

/-- `Q_u(t)` as a function of the system state. -/
noncomputable def Qf (t : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) : ℕ :=
  queue π lam mu z.1 z.2 t u

/-- The service `S_u(s)` offered to queue `u` in slot `s`. -/
noncomputable def Sv (s : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) : ℕ :=
  bS mu u (sched π mu z.2 s u) (z.2 s)

lemma Qf_succ (t : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) : Qf π lam mu u (t + 1) z =
    Qf π lam mu u t z + aS lam u (z.2 (t + 1)) - Sv π mu u (t + 1) z := rfl

lemma meas_sched_u (s : ℕ) : Measurable (fun ω : ℕ → Seed U K => sched π mu ω s u) :=
  measurable_to_countable' (fun k => sched_fiber π mu s u k)

lemma meas_Sv (s : ℕ) : Measurable (Sv (K := K) π mu u s) := by
  have h1 : Measurable (fun p : Fin K × Seed U K => bS mu u p.1 p.2) :=
    measurable_from_prod_countable_right (fun k => meas_bS mu u k)
  have h2 : Measurable (fun z : (Fin U → ℕ) × (ℕ → Seed U K) => (sched π mu z.2 s u, z.2 s)) :=
    ((meas_sched_u π mu u s).comp measurable_snd).prodMk
      ((measurable_pi_apply s).comp measurable_snd)
  exact h1.comp h2

lemma meas_Qf : ∀ t, Measurable (Qf (K := K) π lam mu u t)
  | 0 => (measurable_pi_apply u).comp measurable_fst
  | t + 1 => by
    have : Qf (K := K) π lam mu u (t + 1) = (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 - p.2.2) ∘
        (fun z => (Qf π lam mu u t z, aS lam u (z.2 (t + 1)), Sv π mu u (t + 1) z)) := rfl
    rw [this]
    exact (measurable_of_countable _).comp ((meas_Qf t).prodMk
      (((meas_aS (K := K) lam u).comp ((measurable_pi_apply (t + 1)).comp
        (measurable_snd (α := Fin U → ℕ) (β := ℕ → Seed U K)))).prodMk
        (meas_Sv π mu u (t + 1))))

lemma Qf_bound (t : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) :
    |(Qf π lam mu u t z : ℝ) - z.1 u| ≤ t := by
  induction t with
  | zero => simp [Qf, queue]
  | succ t ih =>
    have h1 : |(Qf π lam mu u (t + 1) z : ℝ) - Qf π lam mu u t z| ≤ 1 := by
      rw [Qf_succ]; exact genie_incr_bound _ _ _ (aS_le _ _ _) (bS_le _ _ _ _)
    calc |(Qf π lam mu u (t + 1) z : ℝ) - z.1 u|
        = |((Qf π lam mu u (t + 1) z : ℝ) - Qf π lam mu u t z) +
            ((Qf π lam mu u t z : ℝ) - z.1 u)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + t := by linarith
      _ = ((t + 1 : ℕ) : ℝ) := by push_cast; ring

lemma natsub_ge (x a b : ℕ) : (x : ℝ) + a - b ≤ ((x + a - b : ℕ) : ℝ) := by
  rcases le_or_gt b (x + a) with h | h
  · rw [Nat.cast_sub h]; push_cast; exact le_refl _
  · rw [Nat.sub_eq_zero_of_le h.le]
    have : (x : ℝ) + a < b := by exact_mod_cast h
    simp only [Nat.cast_zero]; linarith

lemma Qf_lower (t : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) :
    ∑ s ∈ Finset.range t, ((aS lam u (z.2 (s + 1)) : ℝ) - Sv π mu u (s + 1) z) ≤
      (Qf π lam mu u t z : ℝ) - z.1 u := by
  induction t with
  | zero => simp [Qf, queue]
  | succ t ih =>
    rw [Finset.sum_range_succ, Qf_succ]
    have := natsub_ge (Qf π lam mu u t z) (aS lam u (z.2 (t + 1))) (Sv π mu u (t + 1) z)
    linarith

lemma hist_inv (s : ℕ) (y : Seed U K) : ∀ n, n < s → ∀ ω : ℕ → Seed U K,
    hist π mu (Function.update ω s y) n = hist π mu ω n
  | 0, _, _ => rfl
  | n + 1, hn, ω => by
    simp only [hist]
    rw [hist_inv s y n (by omega) ω]
    simp only [offered, Function.update_of_ne (show n + 1 ≠ s by omega)]
    rfl

lemma integral_snd_sys (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν]
    (f : (ℕ → Seed U K) → ℝ) (hf : Measurable f) :
    ∫ z, f z.2 ∂(sysMeasure (K := K) ν) = ∫ ω, f ω ∂(seedMeasure U K) := by
  unfold sysMeasure
  rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  rw [← Measure.snd, Measure.snd_prod]

lemma meas_ind_act (n : ℕ) (h : History U K n) (k : Fin K) :
    MeasurableSet {x : Seed U K | (π.act n h x.2.2) u = k} := by
  have : {x : Seed U K | (π.act n h x.2.2) u = k} =
      ⋃ m ∈ {m : Matching U K | m u = k}, (fun x : Seed U K => x.2.2) ⁻¹' {c | π.act n h c = m} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun m _ =>
    (π.measurableSet_act n h m).preimage (measurable_snd.comp measurable_snd)

/-- Integrating out the seed of slot `s`, with the scheduler's history fixed. -/
lemma sched_fresh (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (s : ℕ) (hs : 1 ≤ s)
    (k : Fin K) (c : Seed U K → ℝ) (hc : Measurable c) (hcb : ∀ x, |c x| ≤ 1) :
    ∫ z, (if sched π mu z.2 s u = k then (1 : ℝ) else 0) * c (z.2 s) ∂(sysMeasure (K := K) ν) =
      ∫ z, (∫ x, (if (π.act (s - 1) (hist π mu z.2 (s - 1)) x.2.2) u = k then (1 : ℝ) else 0) *
        c x ∂(seedLaw U K)) ∂(sysMeasure (K := K) ν) := by
  classical
  set Γ : (Fin U → ℕ) × (ℕ → Seed U K) → Seed U K → ℝ := fun z x =>
    (if (π.act (s - 1) (hist π mu z.2 (s - 1)) x.2.2) u = k then (1 : ℝ) else 0) * c x with hΓ
  have hm : Measurable (Function.uncurry Γ) := by
    have hsum : Function.uncurry Γ = fun p => ∑ h : History U K (s - 1),
        (if hist π mu p.1.2 (s - 1) = h then (1 : ℝ) else 0) *
          ((if (π.act (s - 1) h p.2.2.2) u = k then (1 : ℝ) else 0) * c p.2) := by
      funext p
      simp only [Function.uncurry, hΓ, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    rw [hsum]
    refine Finset.measurable_sum _ fun h _ => ?_
    refine Measurable.mul ?_ (Measurable.mul ?_ (hc.comp measurable_snd))
    · exact Measurable.ite ((hist_fiber π mu (s - 1) h).preimage
        (measurable_snd.comp measurable_fst)) measurable_const measurable_const
    · exact Measurable.ite ((meas_ind_act π u (s - 1) h k).preimage measurable_snd)
        measurable_const measurable_const
  have hb : ∀ z x, |Γ z x| ≤ 1 := by
    intro z x
    simp only [hΓ]
    split_ifs
    · simpa using hcb x
    · simp
  have hinv : ∀ z x y, Γ (z.1, Function.update z.2 s y) x = Γ z x := by
    intro z x y
    simp only [hΓ]
    rw [hist_inv π mu s y (s - 1) (by omega) z.2]
  have := integral_fresh ν s Γ hm 1 hb hinv
  refine Eq.trans ?_ this
  congr 1

lemma E_arr (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (s : ℕ) (h0 : 0 ≤ lam u)
    (h1 : lam u ≤ 1) :
    ∫ z, (aS lam u (z.2 s) : ℝ) ∂(sysMeasure (K := K) ν) = lam u := by
  have hm : Measurable (Function.uncurry fun (_ : (Fin U → ℕ) × (ℕ → Seed U K)) (x : Seed U K) =>
      (aS lam u x : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp ((meas_aS lam u).comp measurable_snd)
  have := integral_fresh ν s (fun _ x => (aS lam u x : ℝ)) hm 1
    (fun _ x => by have := aS_le (K := K) lam u x; rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h])
    (fun _ _ _ => rfl)
  refine this.trans ?_
  have h2 := one_coin' (seedLaw U K) (fun x : Seed U K => ((x.1 u : unitInterval) : ℝ) ≤ lam u)
    (measurableSet_arrSet lam u) (fun n => (n : ℝ))
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_zero, mul_one, zero_add] at h2
  have h3 : ∫ x, (aS lam u x : ℝ) ∂(seedLaw U K) = lam u := by
    simp only [aS, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [h2]
    exact seedLaw_arrSet lam u h0 h1
  simp only [h3, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

lemma int_ind_sched (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (s : ℕ) (k : Fin K) :
    Integrable (fun z => if sched π mu z.2 s u = k then (1 : ℝ) else 0) (sysMeasure (K := K) ν) :=
  int_of_bdd _ _ (Measurable.ite ((sched_fiber π mu s u k).preimage measurable_snd)
    measurable_const measurable_const) 1 (fun z => by split_ifs <;> simp)

lemma E_serv (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (s : ℕ) (hs : 1 ≤ s)
    (hmu : ∀ k, 0 ≤ mu u k ∧ mu u k ≤ 1) :
    ∫ z, (Sv π mu u s z : ℝ) ∂(sysMeasure (K := K) ν) =
      ∑ k : Fin K, mu u k * ∫ z, (if sched π mu z.2 s u = k then (1 : ℝ) else 0)
        ∂(sysMeasure (K := K) ν) := by
  have hpt : (fun z => (Sv π mu u s z : ℝ)) = fun z => ∑ k : Fin K,
      (if sched π mu z.2 s u = k then (1 : ℝ) else 0) * (bS mu u k (z.2 s) : ℝ) := by
    funext z
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [Sv]
  rw [hpt, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    have hbS : ∀ x, |(bS mu u k x : ℝ)| ≤ 1 := by
      intro x; have := bS_le mu u k x
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]
    rw [sched_fresh π mu u ν s hs k (fun x => (bS mu u k x : ℝ))
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (meas_bS mu u k)) hbS]
    have hin : ∀ z : (Fin U → ℕ) × (ℕ → Seed U K),
        ∫ x, (if (π.act (s - 1) (hist π mu z.2 (s - 1)) x.2.2) u = k then (1 : ℝ) else 0) *
          (bS mu u k x : ℝ) ∂(seedLaw U K) =
        mu u k * ∫ x, (if (π.act (s - 1) (hist π mu z.2 (s - 1)) x.2.2) u = k then (1 : ℝ) else 0)
          ∂(seedLaw U K) := fun z =>
      serv_coin mu u k (hmu k).1 (hmu k).2
        (fun c => if (π.act (s - 1) (hist π mu z.2 (s - 1)) c) u = k then (1 : ℝ) else 0)
    simp_rw [hin]
    rw [integral_const_mul]
    have hR := sched_fresh π mu u ν s hs k (fun _ => (1 : ℝ)) measurable_const (fun _ => by simp)
    simp only [mul_one] at hR
    rw [hR]
  · intro k _
    exact int_of_bdd _ _ (Measurable.mul (Measurable.ite ((sched_fiber π mu s u k).preimage
      measurable_snd) measurable_const measurable_const)
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        ((meas_bS mu u k).comp ((measurable_pi_apply s).comp measurable_snd)))) 1
      (fun z => by
        have := bS_le mu u k (z.2 s)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> split_ifs <;> simp [h])

end Pol

/-! ## The coupled genie -/

/-- Service rates in which every link of queue `u'` has the optimal rate `μ*_{u'}`. -/
def muS (mu : Fin U → Fin K → ℝ) (kstar : Fin U → Fin K) : Fin U → Fin K → ℝ :=
  fun u' _ => mu u' (kstar u')

lemma bS_mono (mu : Fin U → Fin K → ℝ) (kstar : Fin U → Fin K) (u : Fin U) (k : Fin K)
    (hk : mu u k ≤ mu u (kstar u)) (x : Seed U K) : bS mu u k x ≤ bS (muS mu kstar) u k x := by
  unfold bS muS
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (h1.trans hk) h2
  · exact Nat.zero_le _
  · exact le_refl _

lemma meas_act_fiber (π : Policy U K) (u : Fin U) (n : ℕ) (h : History U K n) (k : Fin K) :
    MeasurableSet {c : unitInterval | (π.act n h c) u = k} := by
  have : {c : unitInterval | (π.act n h c) u = k} =
      ⋃ m ∈ {m : Matching U K | m u = k}, {c | π.act n h c = m} := by
    ext c; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun m _ => π.measurableSet_act n h m

/-- Independence of the scheduler's seed from the arrival and service seeds of the same slot. -/
lemma indep_sched (g : unitInterval → ℝ) (hg : Measurable g) (Cg : ℝ) (hgb : ∀ c, |g c| ≤ Cg)
    (f : (Fin U → unitInterval) → (Fin U → Fin K → unitInterval) → ℝ)
    (hf : Measurable (Function.uncurry f)) (Cf : ℝ) (hfb : ∀ a b, |f a b| ≤ Cf) :
    ∫ x, g x.2.2 * f x.1 x.2.1 ∂(seedLaw U K) =
      (∫ x, g x.2.2 ∂(seedLaw U K)) * ∫ x, f x.1 x.2.1 ∂(seedLaw U K) := by
  unfold seedLaw
  rw [show (volume : Measure (Seed U K)) = (volume : Measure (Fin U → unitInterval)).prod
    ((volume : Measure (Fin U → Fin K → unitInterval)).prod volume) from rfl]
  have hfm : Measurable (fun x : (Fin U → unitInterval) × ((Fin U → Fin K → unitInterval) × unitInterval) =>
      f x.1 x.2.1) := hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hgm : Measurable (fun x : (Fin U → unitInterval) × ((Fin U → Fin K → unitInterval) × unitInterval) =>
      g x.2.2) := hg.comp (measurable_snd.comp measurable_snd)
  have i1 : Integrable (fun x : (Fin U → unitInterval) × ((Fin U → Fin K → unitInterval) × unitInterval) =>
      g x.2.2 * f x.1 x.2.1) ((volume : Measure (Fin U → unitInterval)).prod
        ((volume : Measure (Fin U → Fin K → unitInterval)).prod volume)) :=
    int_of_bdd _ _ (hgm.mul hfm) (Cg * Cf) (fun x => by
      rw [abs_mul]
      exact mul_le_mul (hgb _) (hfb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hgb x.2.2)))
  have i2 := int_of_bdd ((volume : Measure (Fin U → unitInterval)).prod
        ((volume : Measure (Fin U → Fin K → unitInterval)).prod volume)) _ hgm Cg (fun x => hgb _)
  have i3 := int_of_bdd ((volume : Measure (Fin U → unitInterval)).prod
        ((volume : Measure (Fin U → Fin K → unitInterval)).prod volume)) _ hfm Cf (fun x => hfb _ _)
  rw [integral_prod _ i1, integral_prod _ i2, integral_prod _ i3]
  have e1 : ∀ a : Fin U → unitInterval,
      ∫ y : (Fin U → Fin K → unitInterval) × unitInterval, g y.2 * f a y.1
        ∂((volume : Measure (Fin U → Fin K → unitInterval)).prod volume) =
      (∫ b, f a b) * ∫ c, g c := by
    intro a
    rw [← integral_prod_mul (μ := (volume : Measure (Fin U → Fin K → unitInterval)))
      (ν := (volume : Measure unitInterval)) (f a) g]
    congr 1; funext y; ring
  have e2 : ∫ y : (Fin U → Fin K → unitInterval) × unitInterval, g y.2
        ∂((volume : Measure (Fin U → Fin K → unitInterval)).prod volume) = ∫ c, g c := by
    simpa using integral_prod_mul (μ := (volume : Measure (Fin U → Fin K → unitInterval)))
      (ν := (volume : Measure unitInterval)) (fun _ => (1 : ℝ)) g
  have e3 : ∀ a : Fin U → unitInterval,
      ∫ y : (Fin U → Fin K → unitInterval) × unitInterval, f a y.1
        ∂((volume : Measure (Fin U → Fin K → unitInterval)).prod volume) = ∫ b, f a b := by
    intro a
    simpa using integral_prod_mul (μ := (volume : Measure (Fin U → Fin K → unitInterval)))
      (ν := (volume : Measure unitInterval)) (f a) (fun _ => (1 : ℝ))
  simp only [e1, e2, e3, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]
  rw [integral_mul_const]
  ring

lemma indep_sched' (g : unitInterval → ℝ) (hg : Measurable g) (Cg : ℝ) (hgb : ∀ c, |g c| ≤ Cg)
    (f : Seed U K → ℝ) (hf : Measurable f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (hinv : ∀ (x : Seed U K) (c : unitInterval), f (x.1, x.2.1, c) = f x) :
    ∫ x, g x.2.2 * f x ∂(seedLaw U K) =
      (∫ x, g x.2.2 ∂(seedLaw U K)) * ∫ x, f x ∂(seedLaw U K) := by
  have hm : Measurable (Function.uncurry fun (a : Fin U → unitInterval)
      (b : Fin U → Fin K → unitInterval) => f (a, b, 0)) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have e1 : ∫ x, g x.2.2 * f x ∂(seedLaw U K) = ∫ x, g x.2.2 * f (x.1, x.2.1, 0) ∂(seedLaw U K) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      show g x.2.2 * f x = g x.2.2 * f (x.1, x.2.1, 0)
      rw [hinv x 0])
  have e2 : ∫ x, f x ∂(seedLaw U K) = ∫ x, f (x.1, x.2.1, 0) ∂(seedLaw U K) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      show f x = f (x.1, x.2.1, 0)
      rw [hinv x 0])
  rw [e1, e2]
  exact indep_sched g hg Cg hgb (fun a b => f (a, b, 0)) hm Cf (fun a b => hfb _)

/-- Two coins where the service coin is read on a link chosen by the scheduler's seed:
since every link has rate `μ*_u` under `muS`, the choice does not matter. -/
lemma two_coin_sel (lam : Fin U → ℝ) (mu : Fin U → Fin K → ℝ) (kstar : Fin U → Fin K)
    (u : Fin U) (κ : unitInterval → Fin K) (hκ : ∀ k, MeasurableSet {c | κ c = k})
    (ha0 : 0 ≤ lam u) (ha1 : lam u ≤ 1) (hb0 : 0 ≤ mu u (kstar u)) (hb1 : mu u (kstar u) ≤ 1)
    (φ : ℕ → ℕ → ℝ) :
    ∫ x, φ (aS lam u x) (bS (muS mu kstar) u (κ x.2.2) x) ∂(seedLaw U K) =
      (1 - lam u) * ((1 - mu u (kstar u)) * φ 0 0 + mu u (kstar u) * φ 0 1) +
        lam u * ((1 - mu u (kstar u)) * φ 1 0 + mu u (kstar u) * φ 1 1) := by
  classical
  set F := (1 - lam u) * ((1 - mu u (kstar u)) * φ 0 0 + mu u (kstar u) * φ 0 1) +
        lam u * ((1 - mu u (kstar u)) * φ 1 0 + mu u (kstar u) * φ 1 1) with hF
  set Cφ := |φ 0 0| + |φ 0 1| + |φ 1 0| + |φ 1 1| with hCφ
  have hφb : ∀ a b, a ≤ 1 → b ≤ 1 → |φ a b| ≤ Cφ := by
    intro a b ha hb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with h1 | h1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with h2 | h2 <;> subst h1 h2 <;>
      simp only [hCφ] <;> linarith [abs_nonneg (φ 0 0), abs_nonneg (φ 0 1),
        abs_nonneg (φ 1 0), abs_nonneg (φ 1 1)]
  have hpt : (fun x : Seed U K => φ (aS lam u x) (bS (muS mu kstar) u (κ x.2.2) x)) = fun x =>
      ∑ k : Fin K, (if κ x.2.2 = k then (1 : ℝ) else 0) *
        φ (aS lam u x) (bS (muS mu kstar) u k x) := by
    funext x
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp
  have hmk : ∀ k : Fin K, Measurable (fun x : Seed U K => (if κ x.2.2 = k then (1 : ℝ) else 0)) :=
    fun k => Measurable.ite ((hκ k).preimage (measurable_snd.comp measurable_snd))
      measurable_const measurable_const
  have hmφ : ∀ k : Fin K, Measurable (fun x : Seed U K => φ (aS lam u x) (bS (muS mu kstar) u k x)) :=
    fun k => (measurable_of_countable (fun q : ℕ × ℕ => φ q.1 q.2)).comp
      ((meas_aS lam u).prodMk (meas_bS (muS mu kstar) u k))
  rw [hpt, integral_finsetSum]
  swap
  · intro k _
    exact int_of_bdd _ _ ((hmk k).mul (hmφ k)) Cφ (fun x => by
      rw [abs_mul]
      have := hφb _ _ (aS_le lam u x) (bS_le (muS mu kstar) u k x)
      split_ifs <;> simp <;> linarith [abs_nonneg (φ (aS lam u x) (bS (muS mu kstar) u k x))])
  have hterm : ∀ k : Fin K, ∫ x, (if κ x.2.2 = k then (1 : ℝ) else 0) *
        φ (aS lam u x) (bS (muS mu kstar) u k x) ∂(seedLaw U K) =
      (∫ x, (if κ x.2.2 = k then (1 : ℝ) else 0) ∂(seedLaw U K)) * F := by
    intro k
    have hf : Measurable (Function.uncurry fun (a : Fin U → unitInterval)
        (b : Fin U → Fin K → unitInterval) =>
          φ (if ((a u : unitInterval) : ℝ) ≤ lam u then 1 else 0)
            (if ((b u k : unitInterval) : ℝ) ≤ mu u (kstar u) then 1 else 0)) := by
      refine (measurable_of_countable (fun q : ℕ × ℕ => φ q.1 q.2)).comp (Measurable.prodMk ?_ ?_)
      · exact Measurable.ite (measurableSet_I_le _ ((measurable_pi_apply u).comp measurable_fst) _)
          measurable_const measurable_const
      · exact Measurable.ite (measurableSet_I_le _ ((measurable_pi_apply k).comp
          ((measurable_pi_apply u).comp measurable_snd)) _) measurable_const measurable_const
    have := indep_sched (fun c => if κ c = k then (1 : ℝ) else 0)
      (Measurable.ite (hκ k) measurable_const measurable_const) 1 (fun c => by split_ifs <;> simp)
      (fun (a : Fin U → unitInterval) (b : Fin U → Fin K → unitInterval) =>
          φ (if ((a u : unitInterval) : ℝ) ≤ lam u then 1 else 0)
            (if ((b u k : unitInterval) : ℝ) ≤ mu u (kstar u) then 1 else 0)) hf Cφ
      (fun a b => hφb _ _ (by split_ifs <;> omega) (by split_ifs <;> omega))
    refine this.trans ?_
    congr 1
    have h2 := two_coin lam (muS mu kstar) u k ha0 ha1 hb0 hb1 φ
    exact h2
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← integral_finsetSum _ (fun k _ => int_of_bdd _ _ (hmk k) 1
    (fun x => by split_ifs <;> simp))]
  have : (fun x : Seed U K => ∑ k : Fin K, (if κ x.2.2 = k then (1 : ℝ) else 0)) = fun _ => 1 := by
    funext x; rw [Finset.sum_ite_eq]; simp
  rw [this]; simp

section Coupled

variable (π : Policy U K) (lam : Fin U → ℝ) (mu : Fin U → Fin K → ℝ) (kstar : Fin U → Fin K)
  (u : Fin U)

/-- The service the coupled genie receives in slot `s`: the uniform of the link scheduled by the
policy, compared with the optimal rate `μ*_u`. -/
noncomputable def Sc (s : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) : ℕ :=
  bS (muS mu kstar) u (sched π mu z.2 s u) (z.2 s)

/-- The coupled genie queue. -/
noncomputable def Gc : ℕ → (Fin U → ℕ) × (ℕ → Seed U K) → ℕ
  | 0, z => z.1 u
  | j + 1, z => Gc j z + aS lam u (z.2 (j + 1)) - Sc π mu kstar u (j + 1) z

lemma Gc_succ (j : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) : Gc π lam mu kstar u (j + 1) z =
    Gc π lam mu kstar u j z + aS lam u (z.2 (j + 1)) - Sc π mu kstar u (j + 1) z := rfl

lemma meas_Sc (s : ℕ) : Measurable (Sc (K := K) π mu kstar u s) := by
  have h1 : Measurable (fun p : Fin K × Seed U K => bS (muS mu kstar) u p.1 p.2) :=
    measurable_from_prod_countable_right (fun k => meas_bS (muS mu kstar) u k)
  have h2 : Measurable (fun z : (Fin U → ℕ) × (ℕ → Seed U K) => (sched π mu z.2 s u, z.2 s)) :=
    ((meas_sched_u π mu u s).comp measurable_snd).prodMk
      ((measurable_pi_apply s).comp measurable_snd)
  exact h1.comp h2

lemma meas_Gc : ∀ t, Measurable (Gc (K := K) π lam mu kstar u t)
  | 0 => (measurable_pi_apply u).comp measurable_fst
  | t + 1 => by
    have : Gc (K := K) π lam mu kstar u (t + 1) = (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 - p.2.2) ∘
        (fun z => (Gc π lam mu kstar u t z, aS lam u (z.2 (t + 1)), Sc π mu kstar u (t + 1) z)) :=
      rfl
    rw [this]
    exact (measurable_of_countable _).comp ((meas_Gc t).prodMk
      (((meas_aS (K := K) lam u).comp ((measurable_pi_apply (t + 1)).comp
        (measurable_snd (α := Fin U → ℕ) (β := ℕ → Seed U K)))).prodMk
        (meas_Sc π mu kstar u (t + 1))))

lemma sched_inv (s : ℕ) (y : Seed U K) (r : ℕ) (hr : r < s) (ω : ℕ → Seed U K) :
    sched π mu (Function.update ω s y) r = sched π mu ω r := by
  unfold sched
  rw [hist_inv π mu s y (r - 1) (by omega) ω, Function.update_of_ne (by omega : r ≠ s)]

lemma Gc_inv : ∀ (j s : ℕ), j < s → ∀ (z : (Fin U → ℕ) × (ℕ → Seed U K)) (y : Seed U K),
    Gc π lam mu kstar u j (z.1, Function.update z.2 s y) = Gc π lam mu kstar u j z
  | 0, _, _, _, _ => rfl
  | j + 1, s, hs, z, y => by
    rw [Gc_succ, Gc_succ, Gc_inv j s (by omega) z y]
    simp only [Sc, sched_inv π mu s y (j + 1) hs z.2,
      Function.update_of_ne (show j + 1 ≠ s by omega)]

lemma Gc_bound (t : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)) :
    |(Gc π lam mu kstar u t z : ℝ) - z.1 u| ≤ t := by
  induction t with
  | zero => simp [Gc]
  | succ t ih =>
    have h1 : |(Gc π lam mu kstar u (t + 1) z : ℝ) - Gc π lam mu kstar u t z| ≤ 1 := by
      rw [Gc_succ]; exact genie_incr_bound _ _ _ (aS_le _ _ _) (bS_le _ _ _ _)
    calc |(Gc π lam mu kstar u (t + 1) z : ℝ) - z.1 u|
        = |((Gc π lam mu kstar u (t + 1) z : ℝ) - Gc π lam mu kstar u t z) +
            ((Gc π lam mu kstar u t z : ℝ) - z.1 u)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + t := by linarith
      _ = ((t + 1 : ℕ) : ℝ) := by push_cast; ring

/-- The one-step transition operator of the genie queue, acting on test functions of
`(Q_u(0), Q*_u(j))`. -/
noncomputable def Tk (ψ : ℕ → ℕ → ℝ) (q g : ℕ) : ℝ :=
  (1 - lam u) * ((1 - mu u (kstar u)) * ψ q (g + 0 - 0) + mu u (kstar u) * ψ q (g + 0 - 1)) +
    lam u * ((1 - mu u (kstar u)) * ψ q (g + 1 - 0) + mu u (kstar u) * ψ q (g + 1 - 1))

lemma Tk_bound (hl0 : 0 ≤ lam u) (hl1 : lam u ≤ 1) (hm0 : 0 ≤ mu u (kstar u))
    (hm1 : mu u (kstar u) ≤ 1) (ψ : ℕ → ℕ → ℝ) (C : ℝ) (hC : ∀ q g, |ψ q g| ≤ C) (q g : ℕ) :
    |Tk lam mu kstar u ψ q g| ≤ C := by
  unfold Tk
  have a1 := abs_le.1 (hC q (g + 0 - 0))
  have a2 := abs_le.1 (hC q (g + 0 - 1))
  have a3 := abs_le.1 (hC q (g + 1 - 0))
  have a4 := abs_le.1 (hC q (g + 1 - 1))
  have w1 := mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hm1)
  have w2 := mul_nonneg (sub_nonneg.2 hl1) hm0
  have w3 := mul_nonneg hl0 (sub_nonneg.2 hm1)
  have w4 := mul_nonneg hl0 hm0
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg w1 (by linarith : (0:ℝ) ≤ C - ψ q (g + 0 - 0)),
    mul_nonneg w2 (by linarith : (0:ℝ) ≤ C - ψ q (g + 0 - 1)),
    mul_nonneg w3 (by linarith : (0:ℝ) ≤ C - ψ q (g + 1 - 0)),
    mul_nonneg w4 (by linarith : (0:ℝ) ≤ C - ψ q (g + 1 - 1)),
    mul_nonneg w1 (by linarith : (0:ℝ) ≤ C + ψ q (g + 0 - 0)),
    mul_nonneg w2 (by linarith : (0:ℝ) ≤ C + ψ q (g + 0 - 1)),
    mul_nonneg w3 (by linarith : (0:ℝ) ≤ C + ψ q (g + 1 - 0)),
    mul_nonneg w4 (by linarith : (0:ℝ) ≤ C + ψ q (g + 1 - 1))]

lemma meas_actU (j : ℕ) : Measurable (fun p : ((Fin U → ℕ) × (ℕ → Seed U K)) × Seed U K =>
    (π.act j (hist π mu p.1.2 j) p.2.2.2) u) := by
  apply measurable_to_countable'
  intro k
  have : (fun p : ((Fin U → ℕ) × (ℕ → Seed U K)) × Seed U K =>
      (π.act j (hist π mu p.1.2 j) p.2.2.2) u) ⁻¹' {k} =
      ⋃ h : History U K j, ((fun p : ((Fin U → ℕ) × (ℕ → Seed U K)) × Seed U K => p.1.2) ⁻¹'
        {ω | hist π mu ω j = h}) ∩
        ((fun p : ((Fin U → ℕ) × (ℕ → Seed U K)) × Seed U K => p.2) ⁻¹'
          {x | (π.act j h x.2.2) u = k}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq]
    constructor
    · intro hk; exact ⟨_, rfl, hk⟩
    · rintro ⟨h, rfl, hk⟩; exact hk
  rw [this]
  exact MeasurableSet.iUnion fun h => ((hist_fiber π mu j h).preimage
    (measurable_snd.comp measurable_fst)).inter ((meas_ind_act π u j h k).preimage measurable_snd)

lemma coupled_step (hl0 : 0 ≤ lam u) (hl1 : lam u ≤ 1) (hm0 : 0 ≤ mu u (kstar u))
    (hm1 : mu u (kstar u) ≤ 1) (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (j : ℕ)
    (ψ : ℕ → ℕ → ℝ) (C : ℝ) (hC : ∀ q g, |ψ q g| ≤ C) :
    ∫ z, ψ (z.1 u) (Gc π lam mu kstar u (j + 1) z) ∂(sysMeasure (K := K) ν) =
      ∫ z, Tk lam mu kstar u ψ (z.1 u) (Gc π lam mu kstar u j z) ∂(sysMeasure (K := K) ν) := by
  classical
  set Γ : (Fin U → ℕ) × (ℕ → Seed U K) → Seed U K → ℝ := fun z x =>
    ψ (z.1 u) (Gc π lam mu kstar u j z + aS lam u x -
      bS (muS mu kstar) u ((π.act j (hist π mu z.2 j) x.2.2) u) x) with hΓ
  have hm : Measurable (Function.uncurry Γ) := by
    have h1 : Measurable (fun p : ((Fin U → ℕ) × (ℕ → Seed U K)) × Seed U K =>
        bS (muS mu kstar) u ((π.act j (hist π mu p.1.2 j) p.2.2.2) u) p.2) := by
      have h0 : Measurable (fun q : Fin K × Seed U K => bS (muS mu kstar) u q.1 q.2) :=
        measurable_from_prod_countable_right (fun k => meas_bS (muS mu kstar) u k)
      exact h0.comp ((meas_actU π mu u j).prodMk measurable_snd)
    have : Function.uncurry Γ = (fun r : ℕ × ℕ × ℕ × ℕ => ψ r.1 (r.2.1 + r.2.2.1 - r.2.2.2)) ∘
        (fun p : ((Fin U → ℕ) × (ℕ → Seed U K)) × Seed U K => (p.1.1 u,
          Gc π lam mu kstar u j p.1, aS lam u p.2,
          bS (muS mu kstar) u ((π.act j (hist π mu p.1.2 j) p.2.2.2) u) p.2)) := rfl
    rw [this]
    exact (measurable_of_countable _).comp (((measurable_pi_apply u).comp
      (measurable_fst.comp measurable_fst)).prodMk
      (((meas_Gc π lam mu kstar u j).comp measurable_fst).prodMk
        (((meas_aS lam u).comp measurable_snd).prodMk h1)))
  have hb : ∀ z x, |Γ z x| ≤ C := fun z x => hC _ _
  have hinv : ∀ z x y, Γ (z.1, Function.update z.2 (j + 1) y) x = Γ z x := by
    intro z x y
    simp only [hΓ]
    rw [Gc_inv π lam mu kstar u j (j + 1) (by omega) z y,
      hist_inv π mu (j + 1) y j (by omega) z.2]
  have := integral_fresh ν (j + 1) Γ hm C hb hinv
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · congr 1; funext z
    simp only [hΓ]
    have := two_coin_sel lam mu kstar u (fun c => (π.act j (hist π mu z.2 j) c) u)
      (fun k => meas_act_fiber π u j _ k) hl0 hl1 hm0 hm1
      (fun a b => ψ (z.1 u) (Gc π lam mu kstar u j z + a - b))
    exact this

lemma G_step (hl0 : 0 ≤ lam u) (hl1 : lam u ≤ 1) (hm0 : 0 ≤ mu u (kstar u))
    (hm1 : mu u (kstar u) ≤ 1) (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] (j : ℕ)
    (ψ : ℕ → ℕ → ℝ) (C : ℝ) (hC : ∀ q g, |ψ q g| ≤ C) :
    ∫ z, ψ (z.1 u) (G lam mu kstar u (j + 1) z) ∂(sysMeasure (K := K) ν) =
      ∫ z, Tk lam mu kstar u ψ (z.1 u) (G lam mu kstar u j z) ∂(sysMeasure (K := K) ν) := by
  set Γ : (Fin U → ℕ) × (ℕ → Seed U K) → Seed U K → ℝ := fun z x =>
    ψ (z.1 u) (G lam mu kstar u j z + aS lam u x - bS mu u (kstar u) x) with hΓ
  have hm : Measurable (Function.uncurry Γ) := by
    have : Function.uncurry Γ = (fun r : ℕ × ℕ × ℕ × ℕ => ψ r.1 (r.2.1 + r.2.2.1 - r.2.2.2)) ∘
        (fun p : ((Fin U → ℕ) × (ℕ → Seed U K)) × Seed U K => (p.1.1 u,
          G lam mu kstar u j p.1, aS lam u p.2, bS mu u (kstar u) p.2)) := rfl
    rw [this]
    exact (measurable_of_countable _).comp (((measurable_pi_apply u).comp
      (measurable_fst.comp measurable_fst)).prodMk
      (((meas_G lam mu kstar u j).comp measurable_fst).prodMk
        (((meas_aS lam u).comp measurable_snd).prodMk
          ((meas_bS mu u (kstar u)).comp measurable_snd))))
  have hinv : ∀ z x y, Γ (z.1, Function.update z.2 (j + 1) y) x = Γ z x := by
    intro z x y
    simp only [hΓ]
    rw [G_inv lam mu kstar u j (j + 1) (by omega) z y]
  have := integral_fresh ν (j + 1) Γ hm C (fun z x => hC _ _) hinv
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · congr 1; funext z
    simp only [hΓ]
    exact two_coin lam mu u (kstar u) hl0 hl1 hm0 hm1
      (fun a b => ψ (z.1 u) (G lam mu kstar u j z + a - b))

/-- The coupled genie has the same joint law with `Q_u(0)` as the genie. -/
lemma coupled_law (hl0 : 0 ≤ lam u) (hl1 : lam u ≤ 1) (hm0 : 0 ≤ mu u (kstar u))
    (hm1 : mu u (kstar u) ≤ 1) (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν] :
    ∀ (j : ℕ) (ψ : ℕ → ℕ → ℝ) (C : ℝ), (∀ q g, |ψ q g| ≤ C) →
    ∫ z, ψ (z.1 u) (Gc π lam mu kstar u j z) ∂(sysMeasure (K := K) ν) =
      ∫ z, ψ (z.1 u) (G lam mu kstar u j z) ∂(sysMeasure (K := K) ν)
  | 0, _, _, _ => rfl
  | j + 1, ψ, C, hC => by
    rw [coupled_step π lam mu kstar u hl0 hl1 hm0 hm1 ν j ψ C hC,
      G_step lam mu kstar u hl0 hl1 hm0 hm1 ν j ψ C hC]
    exact coupled_law hl0 hl1 hm0 hm1 ν j _ C (Tk_bound lam mu kstar u hl0 hl1 hm0 hm1 ψ C hC)

/-- Pathwise, the coupled genie is never longer than the policy's queue. -/
lemma Gc_le_Qf (hmono : ∀ k, mu u k ≤ mu u (kstar u)) :
    ∀ (s : ℕ) (z : (Fin U → ℕ) × (ℕ → Seed U K)), Gc π lam mu kstar u s z ≤ Qf π lam mu u s z
  | 0, _ => le_refl _
  | s + 1, z => by
    rw [Gc_succ, Qf_succ]
    have h1 := Gc_le_Qf hmono s z
    have h2 : Sv π mu u (s + 1) z ≤ Sc π mu kstar u (s + 1) z :=
      bS_mono mu kstar u _ (hmono _) _
    omega

lemma step_ineq (x y a b b' : ℕ) (hxy : y ≤ x) (ha : a ≤ 1) (hb : b ≤ b') (hb' : b' ≤ 1) :
    (a : ℝ) * ((b' : ℝ) - b) ≤ ((x + a - b : ℕ) : ℝ) - ((y + a - b' : ℕ) : ℝ) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with h | h <;> subst h
  · have : y + 0 - b' ≤ x + 0 - b := by omega
    have : ((y + 0 - b' : ℕ) : ℝ) ≤ ((x + 0 - b : ℕ) : ℝ) := by exact_mod_cast this
    simp only [Nat.cast_zero, zero_mul]; linarith
  · have e1 : x + 1 - b = x + 1 - b := rfl
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have : (y : ℝ) ≤ x := by exact_mod_cast hxy
    linarith

lemma diff_lower (hmono : ∀ k, mu u k ≤ mu u (kstar u)) (s : ℕ)
    (z : (Fin U → ℕ) × (ℕ → Seed U K)) :
    (aS lam u (z.2 (s + 1)) : ℝ) * ((Sc π mu kstar u (s + 1) z : ℝ) - Sv π mu u (s + 1) z) ≤
      (Qf π lam mu u (s + 1) z : ℝ) - Gc π lam mu kstar u (s + 1) z := by
  rw [Gc_succ, Qf_succ]
  exact step_ineq _ _ _ _ _ (Gc_le_Qf π lam mu kstar u hmono s z) (aS_le _ _ _)
    (bS_mono mu kstar u _ (hmono _) _) (bS_le _ _ _ _)

end Coupled

end QBL21

open QBL21 Finset in
theorem solution {U K : ℕ} (hUK : U ≤ K)
    (lam : Fin U → ℝ) (mu : Fin U → Fin K → ℝ) (kstar : Fin U → Fin K)
    (hinst : IsInstance lam mu kstar) (hA2 : ∀ u, lam u < mu u (kstar u))
    (ν : Measure (Fin U → ℕ)) [IsProbabilityMeasure ν]
    (π : Policy U K) (u : Fin U) (t : ℕ) (ht : 1 ≤ t) :
    lam u * ∑ k ∈ univ.erase (kstar u),
        gap mu kstar u k * (sysMeasure (K := K) ν).real {x | sched π mu x.2 t u = k} ≤
      queueRegret lam mu kstar ν π u t := by
  classical
  obtain ⟨hlam, hmu, hA1⟩ := hinst
  have hl0 := (hlam u).1
  have hl1 := (hlam u).2
  have hm0 := (hmu u (kstar u)).1
  have hm1 := (hmu u (kstar u)).2
  have hmono : ∀ k, mu u k ≤ mu u (kstar u) := by
    intro k
    by_cases hk : k = kstar u
    · rw [hk]
    · exact (hA1.2 u k hk).le
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  set P := sysMeasure (K := K) ν with hP
  have hmR : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  have hq0 : Measurable (fun z : (Fin U → ℕ) × (ℕ → Seed U K) => ((z.1 u : ℕ) : ℝ)) :=
    hmR.comp ((measurable_pi_apply u).comp measurable_fst)
  have iQ : Integrable (fun z => (Qf π lam mu u (s + 1) z : ℝ) - z.1 u) P :=
    int_of_bdd _ _ ((hmR.comp (meas_Qf π lam mu u (s + 1))).sub hq0) _
      (Qf_bound π lam mu u (s + 1))
  have iG : Integrable (fun z => (G lam mu kstar u (s + 1) z : ℝ) - z.1 u) P :=
    int_of_bdd _ _ ((hmR.comp (meas_G lam mu kstar u (s + 1))).sub hq0) _
      (G_sub0_bound lam mu kstar u (s + 1))
  have iGc : Integrable (fun z => (Gc π lam mu kstar u (s + 1) z : ℝ) - z.1 u) P :=
    int_of_bdd _ _ ((hmR.comp (meas_Gc π lam mu kstar u (s + 1))).sub hq0) _
      (Gc_bound π lam mu kstar u (s + 1))
  have hQ : queueRegret lam mu kstar ν π u (s + 1) =
      ∫ z, ((Qf π lam mu u (s + 1) z : ℝ) - z.1 u) ∂P -
        ∫ z, ((G lam mu kstar u (s + 1) z : ℝ) - z.1 u) ∂P := by
    unfold queueRegret
    rw [← integral_sub iQ iG]
    congr 1; funext z
    simp only [Qf, G]
    ring
  -- the genie and the coupled genie have the same law jointly with `Q_u(0)`
  have hlaw : ∫ z, ((G lam mu kstar u (s + 1) z : ℝ) - z.1 u) ∂P =
      ∫ z, ((Gc π lam mu kstar u (s + 1) z : ℝ) - z.1 u) ∂P := by
    set T : ℝ := ((s + 1 : ℕ) : ℝ) with hT
    have hT0 : (0 : ℝ) ≤ T := by positivity
    set ψ : ℕ → ℕ → ℝ := fun q g => max (-T) (min T ((g : ℝ) - q)) with hψ
    have hψb : ∀ q g, |ψ q g| ≤ T := by
      intro q g; simp only [hψ]; rw [abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _)
    have hclamp : ∀ x : ℝ, |x| ≤ T → max (-T) (min T x) = x := by
      intro x hx; rw [abs_le] at hx
      rw [min_eq_right hx.2, max_eq_right hx.1]
    have h := coupled_law π lam mu kstar u hl0 hl1 hm0 hm1 ν (s + 1) ψ T hψb
    have e1 : (fun z : (Fin U → ℕ) × (ℕ → Seed U K) => ψ (z.1 u) (G lam mu kstar u (s + 1) z)) =
        fun z => (G lam mu kstar u (s + 1) z : ℝ) - z.1 u := by
      funext z; exact hclamp _ (G_sub0_bound lam mu kstar u (s + 1) z)
    have e2 : (fun z : (Fin U → ℕ) × (ℕ → Seed U K) =>
        ψ (z.1 u) (Gc π lam mu kstar u (s + 1) z)) =
        fun z => (Gc π lam mu kstar u (s + 1) z : ℝ) - z.1 u := by
      funext z; exact hclamp _ (Gc_bound π lam mu kstar u (s + 1) z)
    rw [e1, e2] at h
    exact h.symm
  rw [hQ, hlaw, ← integral_sub iQ iGc]
  -- pathwise lower bound
  have hpt : ∀ z, (aS lam u (z.2 (s + 1)) : ℝ) *
      ((Sc π mu kstar u (s + 1) z : ℝ) - Sv π mu u (s + 1) z) ≤
      ((Qf π lam mu u (s + 1) z : ℝ) - z.1 u) - ((Gc π lam mu kstar u (s + 1) z : ℝ) - z.1 u) := by
    intro z; have := diff_lower π lam mu kstar u hmono s z; linarith
  have iL : Integrable (fun z => (aS lam u (z.2 (s + 1)) : ℝ) *
      ((Sc π mu kstar u (s + 1) z : ℝ) - Sv π mu u (s + 1) z)) P := by
    have m1 : Measurable (fun z : (Fin U → ℕ) × (ℕ → Seed U K) => (aS lam u (z.2 (s + 1)) : ℝ)) :=
      hmR.comp ((meas_aS lam u).comp ((measurable_pi_apply (s + 1)).comp measurable_snd))
    have m2 : Measurable (fun z : (Fin U → ℕ) × (ℕ → Seed U K) =>
        (Sc π mu kstar u (s + 1) z : ℝ)) := hmR.comp (meas_Sc π mu kstar u (s + 1))
    have m3 : Measurable (fun z : (Fin U → ℕ) × (ℕ → Seed U K) =>
        (Sv π mu u (s + 1) z : ℝ)) := hmR.comp (meas_Sv π mu u (s + 1))
    refine int_of_bdd _ _ (m1.mul (m2.sub m3)) 1 ?_
    intro z
    simp only [Sc, Sv]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (aS_le (K := K) lam u (z.2 (s + 1))) with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bS_le (muS mu kstar) u (sched π mu z.2 (s + 1) u)
      (z.2 (s + 1))) with h2 | h2 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bS_le mu u (sched π mu z.2 (s + 1) u)
      (z.2 (s + 1))) with h3 | h3 <;> simp [h1, h2, h3]
  have hmono_int := integral_mono iL (iQ.sub iGc) hpt
  -- the expectation of the lower bound
  set c : Fin K → Seed U K → ℝ := fun k x =>
    (aS lam u x : ℝ) * ((bS (muS mu kstar) u k x : ℝ) - bS mu u k x) with hc
  have hdecomp : ∀ z : (Fin U → ℕ) × (ℕ → Seed U K), (aS lam u (z.2 (s + 1)) : ℝ) *
      ((Sc π mu kstar u (s + 1) z : ℝ) - Sv π mu u (s + 1) z) =
      ∑ k : Fin K, (if sched π mu z.2 (s + 1) u = k then (1 : ℝ) else 0) * c k (z.2 (s + 1)) := by
    intro z
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [hc, Sc, Sv]
  have hcm : ∀ k, Measurable (c k) := fun k =>
    (hmR.comp (meas_aS lam u)).mul ((hmR.comp (meas_bS _ u k)).sub (hmR.comp (meas_bS mu u k)))
  have hcb : ∀ k x, |c k x| ≤ 1 := by
    intro k x; simp only [hc]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (aS_le (K := K) lam u x) with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bS_le (muS mu kstar) u k x) with h2 | h2 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bS_le mu u k x) with h3 | h3 <;> simp [h1, h2, h3]
  have hcint : ∀ k, ∫ x, c k x ∂(seedLaw U K) = lam u * gap mu kstar u k := by
    intro k
    have t1 := two_coin lam (muS mu kstar) u k hl0 hl1 hm0 hm1 (fun a b => (a : ℝ) * b)
    have t2 := two_coin lam mu u k hl0 hl1 (hmu u k).1 (hmu u k).2 (fun a b => (a : ℝ) * b)
    have i1 : Integrable (fun x : Seed U K => (aS lam u x : ℝ) * (bS (muS mu kstar) u k x : ℝ))
        (seedLaw U K) :=
      int_of_bdd _ _ ((hmR.comp (meas_aS lam u)).mul (hmR.comp (meas_bS _ u k))) 1 (fun x => by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (aS_le (K := K) lam u x) with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bS_le (muS mu kstar) u k x) with h2 | h2 <;>
          simp [h1, h2])
    have i2 : Integrable (fun x : Seed U K => (aS lam u x : ℝ) * (bS mu u k x : ℝ))
        (seedLaw U K) :=
      int_of_bdd _ _ ((hmR.comp (meas_aS lam u)).mul (hmR.comp (meas_bS _ u k))) 1 (fun x => by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (aS_le (K := K) lam u x) with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bS_le mu u k x) with h2 | h2 <;>
          simp [h1, h2])
    simp only [hc, mul_sub]
    rw [integral_sub i1 i2, t1, t2]
    simp only [muS, gap, Nat.cast_zero, Nat.cast_one]
    ring
  have hE : ∫ z, (aS lam u (z.2 (s + 1)) : ℝ) *
      ((Sc π mu kstar u (s + 1) z : ℝ) - Sv π mu u (s + 1) z) ∂P =
      ∑ k : Fin K, lam u * gap mu kstar u k * P.real {x | sched π mu x.2 (s + 1) u = k} := by
    simp_rw [hdecomp]
    rw [integral_finsetSum]
    swap
    · intro k _
      refine int_of_bdd _ _ ((Measurable.ite ((sched_fiber π mu (s + 1) u k).preimage
        measurable_snd) measurable_const measurable_const).mul
          ((hcm k).comp ((measurable_pi_apply (s + 1)).comp measurable_snd))) 1 ?_
      intro z
      have := hcb k (z.2 (s + 1))
      split_ifs <;> simpa using this
    apply Finset.sum_congr rfl
    intro k _
    rw [sched_fresh π mu u ν (s + 1) (by omega) k (c k) (hcm k) (hcb k)]
    have hin : ∀ z : (Fin U → ℕ) × (ℕ → Seed U K),
        ∫ x, (if (π.act (s + 1 - 1) (hist π mu z.2 (s + 1 - 1)) x.2.2) u = k then (1 : ℝ) else 0) *
          c k x ∂(seedLaw U K) =
        (lam u * gap mu kstar u k) *
          ∫ x, (if (π.act (s + 1 - 1) (hist π mu z.2 (s + 1 - 1)) x.2.2) u = k then (1 : ℝ) else 0) *
            1 ∂(seedLaw U K) := by
      intro z
      rw [indep_sched' (fun c' => if (π.act (s + 1 - 1) (hist π mu z.2 (s + 1 - 1)) c') u = k
          then (1 : ℝ) else 0) (Measurable.ite (meas_act_fiber π u _ _ k) measurable_const
            measurable_const) 1 (fun c' => by split_ifs <;> simp) (c k) (hcm k) 1 (hcb k)
          (fun x c' => rfl), hcint k]
      simp only [mul_one]
      ring
    simp_rw [hin]
    rw [integral_const_mul]
    have hR := sched_fresh π mu u ν (s + 1) (by omega) k (fun _ => (1 : ℝ)) measurable_const
      (fun _ => by simp)
    simp only [mul_one] at hR ⊢
    rw [← hR, int_ind_eq' P (fun z => sched π mu z.2 (s + 1) u = k)
      ((sched_fiber π mu (s + 1) u k).preimage measurable_snd)]
  rw [hE] at hmono_int
  have hsum : lam u * ∑ k ∈ univ.erase (kstar u),
      gap mu kstar u k * P.real {x | sched π mu x.2 (s + 1) u = k} =
      ∑ k : Fin K, lam u * gap mu kstar u k * P.real {x | sched π mu x.2 (s + 1) u = k} := by
    rw [Finset.mul_sum, Finset.sum_erase]
    · apply Finset.sum_congr rfl; intro k _; ring
    · simp [gap]
  rw [hsum]
  exact hmono_int
