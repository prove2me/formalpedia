-- Prove2me | solution 1 for BatchMaxService.Metric.opt_restrict_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:14:26.043597+00:00
-- url     : https://prove2.me/submissions/40fe26c3-1869-430d-987f-50f35b9669d8

import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput
open BatchMaxService.Metric
theorem M_foldl_max_ge_init' (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => exact le_trans (le_max_left a x) (ih _)
theorem M_foldl_max_ge_mem' (l : List ℝ) (a x : ℝ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (M_foldl_max_ge_init' _ _)
    · exact ih _ hx
theorem M_foldl_max_le (l : List ℝ) (a c : ℝ) (ha : a ≤ c) (hl : ∀ x ∈ l, x ≤ c) :
    l.foldl max a ≤ c := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hl y (by simp))) (fun x hx => hl x (by simp [hx]))
def M_restrictEvent {n : ℕ} (S : Finset ℕ) (e : ServiceEvent n) : ServiceEvent n :=
  ⟨e.time, e.walk, e.batch ∩ S⟩
theorem M_follows_restrict {n : ℕ} (S : Finset ℕ) :
    ∀ (σ : Schedule n) (s : Fin n) (t : ℝ), follows s t σ → follows s t (σ.map (M_restrictEvent S))
  | [], _, _, _ => trivial
  | e :: rest, s, t, ⟨h1, h2, h3⟩ => ⟨h1, h2, M_follows_restrict S rest _ _ h3⟩
theorem M_foldl_union_inter (S : Finset ℕ) :
    ∀ (l : List (Finset ℕ)) (a : Finset ℕ),
      (l.map (· ∩ S)).foldl (· ∪ ·) (a ∩ S) = (l.foldl (· ∪ ·) a) ∩ S
  | [], _ => rfl
  | b :: l, a => by
    simp only [List.map_cons, List.foldl_cons]
    rw [← Finset.union_inter_distrib_right]
    exact M_foldl_union_inter S l (a ∪ b)
theorem solution {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n) (S : Finset ℕ)
    (hS : S ⊆ I.ids) :
    OPT (⟨I.start, S, I.arrival, I.location, fun q hq => I.arrival_nonneg q (hS hq)⟩ :
      RequestInput n) ≤ OPT I := by
  classical
  set J : RequestInput n := ⟨I.start, S, I.arrival, I.location,
    fun q hq => I.arrival_nonneg q (hS hq)⟩ with hJ
  unfold OPT
  apply le_iInf
  intro σ
  obtain ⟨σ, hf1, hf2, hf3, hf4⟩ := σ
  have hfeas : Feasible J (σ.map (M_restrictEvent S)) := by
    refine ⟨M_follows_restrict S σ _ _ hf1, ?_, ?_, ?_⟩
    · intro e he q hq
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      simp only [M_restrictEvent, Finset.mem_inter] at hq
      obtain ⟨_, h2, h3⟩ := hf2 e0 he0 q hq.1
      exact ⟨hq.2, h2, h3⟩
    · exact List.Pairwise.map _ (fun a b h => Disjoint.mono Finset.inter_subset_left
        Finset.inter_subset_left h) hf3
    · rw [List.map_map]
      have : (ServiceEvent.batch ∘ M_restrictEvent S : ServiceEvent n → Finset ℕ) =
          (· ∩ S) ∘ ServiceEvent.batch := by
        funext e; rfl
      rw [this, ← List.map_map]
      have h := M_foldl_union_inter S (σ.map ServiceEvent.batch) ∅
      rw [Finset.empty_inter] at h
      rw [h, hf4]
      exact Finset.inter_eq_right.2 hS
  refine le_trans (iInf_le (fun σ : {σ : Schedule n // Feasible J σ} =>
    ENNReal.ofReal (cost J σ.val)) ⟨_, hfeas⟩) ?_
  apply ENNReal.ofReal_le_ofReal
  unfold cost
  have hmov : movement (σ.map (M_restrictEvent S)) = movement σ := by
    unfold movement; rw [List.map_map]; rfl
  have hdel : delay J (σ.map (M_restrictEvent S)) ≤ delay I σ := by
    unfold delay
    rw [List.map_map]
    apply List.sum_le_sum
    intro e he
    simp only [Function.comp]
    unfold batchDelay
    apply M_foldl_max_le _ _ _ (M_foldl_max_ge_init' _ _)
    intro x hx
    simp only [List.mem_map, Finset.mem_toList, M_restrictEvent, Finset.mem_inter] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact M_foldl_max_ge_mem' _ _ _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq.1, rfl⟩)
  rw [hmov]; linarith
