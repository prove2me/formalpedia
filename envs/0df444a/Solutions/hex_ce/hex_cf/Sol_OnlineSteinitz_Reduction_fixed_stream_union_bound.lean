-- Prove2me | solution 1 for OnlineSteinitz.Reduction.fixed_stream_union_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:28.361173+00:00
-- url     : https://prove2.me/submissions/546876b4-c8ee-44cc-ae74-716c6ff1e88d

import Theorems.hex_41.hex_22.Thm_OnlineSteinitz_Reduction_pathwise_prefix_bound
import Theorems.hex_81.hex_55.Thm_OnlineSteinitz_Reduction_router_completion
import Theorems.hex_af.hex_54.Thm_OnlineSteinitz_Reduction_router_history_facts
import Theorems.hex_98.hex_17.Thm_OnlineSteinitz_Reduction_router_ancestor_dependence
import Theorems.hex_37.hex_cd.Thm_OnlineSteinitz_Reduction_router_finite_measurable
import Theorems.hex_b7.hex_19.Thm_OnlineSteinitz_Reduction_pi_rank_chain_lintegral

open MeasureTheory
open scoped BigOperators
open OnlineSteinitz.Reduction

namespace OnlineSteinitz.Reduction.AsmAux

theorem finMeas_preimage {α β : Type*} [MeasurableSpace α] (f : α → β)
    (hfin : (Set.range f).Finite) (hfib : ∀ b, MeasurableSet (f ⁻¹' {b})) (s : Set β) :
    MeasurableSet (f ⁻¹' s) := by
  have : f ⁻¹' s = ⋃ b ∈ (Set.range f ∩ s), f ⁻¹' {b} := by
    ext a; simp
  rw [this]
  exact (hfin.subset Set.inter_subset_left).measurableSet_biUnion (fun b _ => hfib b)

theorem list_eq_ofFn {T : ℕ} {E : Type*} (v : Fin T → E) (P : E → Prop) (hv : ∀ i, P (v i))
    (l : List E) (n : ℕ) (hl : l.length = n) (hls : l.Sublist (List.ofFn v)) :
    ∃ x : Fin n → E, List.ofFn x = l ∧ ∀ i, P (x i) := by
  subst hl
  refine ⟨l.get, List.ofFn_get l, ?_⟩
  intro i
  have hmem : l.get i ∈ List.ofFn v := hls.subset (List.get_mem l i)
  rw [List.mem_ofFn] at hmem
  obtain ⟨j, hj⟩ := hmem
  rw [← hj]
  exact hv j

end OnlineSteinitz.Reduction.AsmAux

open OnlineSteinitz.Reduction.AsmAux

theorem solution {T : ℕ} (hT : 0 < T) {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ω] (rules : Node T → Signer E Ω)
    (μ : Node T → Measure Ω) [∀ u, IsProbabilityMeasure (μ u)]
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (rules u)) (V W p : ℕ → ℝ)
    (hloc : ∀ u ∈ internalNodes T, ∀ x : Fin u.2.val → E, (∀ i, ‖x i‖ ≤ 1) →
      ENNReal.ofReal (1 - p u.2.val) ≤
        (μ u) {η | terminalGood V W u.2.val (signHistory (rules u) η (List.ofFn x))})
    (v : Fin T → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ENNReal.ofReal (1 - ∑ u ∈ internalNodes T, p u.2.val) ≤
      (tapeLaw μ) {η | prefixGood V W (execute rules η (List.ofFn v))} := by
  classical
  set π : Measure (Node T → Ω) := Measure.pi μ with hπ
  have htape : tapeLaw μ = π := rfl
  rw [htape]
  -- the bad event at node u
  let Bad : Node T → Set (Node T → Ω) := fun u =>
    {η | ¬ terminalGood V W u.2.val
      (proposedHistory ((execute rules η (List.ofFn v)).localHistory u))}
  have hfm := router_finite_measurable rules hr (List.ofFn v)
  have hBadMeas : ∀ u, MeasurableSet (Bad u) := by
    intro u
    exact finMeas_preimage (fun η : Node T → Ω => execute rules η (List.ofFn v)) hfm.1 hfm.2
      {r | ¬ terminalGood V W u.2.val (proposedHistory (r.localHistory u))}
  -- stream at u and its key properties
  have hprop : ∀ u ∈ internalNodes T, ∀ η : Node T → Ω,
      proposedHistory ((execute rules η (List.ofFn v)).localHistory u) =
        signHistory (rules u) (η u)
          (((execute rules η (List.ofFn v)).localHistory u).map Visit.vector) :=
    fun u hu η => (router_history_facts rules η (List.ofFn v) u hu).1
  have hanc : ∀ u ∈ internalNodes T, ∀ η η' : Node T → Ω,
      (∀ x, u.2.val < x.2.val → η x = η' x) →
      ((execute rules η (List.ofFn v)).localHistory u).map Visit.vector =
        ((execute rules η' (List.ofFn v)).localHistory u).map Visit.vector := by
    intro u hu η η' h
    apply router_ancestor_dependence rules (List.ofFn v) u hu η η'
    intro w hw
    exact h w (Finset.mem_filter.mp hw).2.2.2
  -- per node bound
  have hnode : ∀ u ∈ internalNodes T, π (Bad u) ≤ ENNReal.ofReal (p u.2.val) := by
    intro u hu
    have key := pi_rank_chain_lintegral μ (fun x : Node T => x.2.val) {u}
      (fun _ => 1) (fun _ => (Bad u).indicator 1) (fun _ => ENNReal.ofReal (p u.2.val))
      measurable_const (fun _ _ _ => rfl)
      (fun _ _ => measurable_one.indicator (hBadMeas u))
      ?_ ?_
    · simp only [Finset.prod_singleton, one_mul, lintegral_const, measure_univ, mul_one] at key
      rwa [lintegral_indicator_one (hBadMeas u)] at key
    · intro x hx η η' h
      rw [Finset.mem_singleton] at hx
      subst hx
      have hs := hanc x hu η η' (fun y hy => h y (Or.inr hy))
      have he : η x = η' x := h x (Or.inl rfl)
      have : η ∈ Bad x ↔ η' ∈ Bad x := by
        simp only [Bad, Set.mem_ofPred_eq, hprop x hu, hs, he]
      by_cases hη : η ∈ Bad x
      · rw [Set.indicator_of_mem hη, Set.indicator_of_mem (this.mp hη)]; rfl
      · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem (fun h' => hη (this.mpr h'))]
    · intro x hx η
      rw [Finset.mem_singleton] at hx
      subst hx
      set s := ((execute rules η (List.ofFn v)).localHistory x).map Visit.vector with hsdef
      have hpre : (Function.update η x) ⁻¹' (Bad x) =
          {t | ¬ terminalGood V W x.2.val (signHistory (rules x) t s)} := by
        ext t
        simp only [Set.mem_preimage, Bad, Set.mem_ofPred_eq, hprop x hu]
        rw [Function.update_self]
        rw [hanc x hu (Function.update η x t) η]
        intro y hy
        rw [Function.update_of_ne]
        rintro rfl; exact lt_irrefl _ hy
      have hBm : MeasurableSet {t | ¬ terminalGood V W x.2.val (signHistory (rules x) t s)} := by
        rw [← hpre]; exact (hBadMeas x).preimage (measurable_update η)
      have hfun : (fun t => (fun _ : Node T => (Bad x).indicator (1 : (Node T → Ω) → ENNReal)) x
          (Function.update η x t)) =
          ((Function.update η x) ⁻¹' (Bad x)).indicator 1 := by
        funext t
        show (Bad x).indicator (1 : (Node T → Ω) → ENNReal) (Function.update η x t) = _
        by_cases ht : Function.update η x t ∈ Bad x
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ _ from ht)]; rfl
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show t ∉ _ from ht)]
      rw [hfun, lintegral_indicator_one ((hBadMeas x).preimage (measurable_update η)), hpre]
      have hlen := ((router_completion hT rules η v).2 x hu).1
      obtain ⟨x', hx'eq, hx'b⟩ := list_eq_ofFn v (fun e => ‖e‖ ≤ 1) hv s x.2.val
        (by simp [s, hlen]) (router_history_facts rules η (List.ofFn v) x hu).2.2
      have hG := hloc x hu x' hx'b
      rw [hx'eq] at hG
      have hcompl : {t | ¬ terminalGood V W x.2.val (signHistory (rules x) t s)} =
          {t | terminalGood V W x.2.val (signHistory (rules x) t s)}ᶜ := rfl
      rw [hcompl] at hBm ⊢
      rw [prob_compl_eq_one_sub (by simpa using hBm.compl)]
      calc 1 - (μ x) {t | terminalGood V W x.2.val (signHistory (rules x) t s)}
          ≤ 1 - ENNReal.ofReal (1 - p x.2.val) := tsub_le_tsub_left hG 1
        _ ≤ ENNReal.ofReal (p x.2.val) := by
          rw [tsub_le_iff_right]
          calc (1 : ENNReal) = ENNReal.ofReal (p x.2.val + (1 - p x.2.val)) := by
                rw [add_sub_cancel, ENNReal.ofReal_one]
            _ ≤ _ := ENNReal.ofReal_add_le
  have hp0 : ∀ u ∈ internalNodes T, 0 ≤ p u.2.val := by
    intro u hu
    have h := (hloc u hu (fun _ => 0) (by simp)).trans prob_le_one
    rw [ENNReal.ofReal_le_one] at h
    linarith
  set target := {η | prefixGood V W (execute rules η (List.ofFn v))} with htarget
  have hsub : targetᶜ ⊆ ⋃ u ∈ internalNodes T, Bad u := by
    intro η hη
    by_contra hc
    apply hη
    simp only [Set.mem_iUnion, not_exists] at hc
    show prefixGood V W (execute rules η (List.ofFn v))
    apply pathwise_prefix_bound hT rules η v hv V W
    intro u hu
    have := hc u hu
    simpa [Bad] using this
  have h1 : (1 : ENNReal) ≤ π target + ∑ u ∈ internalNodes T, ENNReal.ofReal (p u.2.val) := by
    calc (1 : ENNReal) = π Set.univ := measure_univ.symm
      _ = π (target ∪ targetᶜ) := by rw [Set.union_compl_self]
      _ ≤ π target + π targetᶜ := measure_union_le _ _
      _ ≤ π target + ∑ u ∈ internalNodes T, ENNReal.ofReal (p u.2.val) := by
        gcongr
        calc π targetᶜ ≤ π (⋃ u ∈ internalNodes T, Bad u) := measure_mono hsub
          _ ≤ ∑ u ∈ internalNodes T, π (Bad u) := measure_biUnion_finset_le _ _
          _ ≤ _ := Finset.sum_le_sum hnode
  rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg hp0), ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg hp0]
  exact tsub_le_iff_right.mpr h1
