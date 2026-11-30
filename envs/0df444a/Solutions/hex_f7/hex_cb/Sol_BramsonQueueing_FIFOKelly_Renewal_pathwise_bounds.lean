-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.Renewal.pathwise_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:48:06.303338+00:00
-- url     : https://prove2.me/submissions/83b7ee17-0854-41b1-928a-8e73167b735a

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal
open BramsonQueueing.FIFOKelly

namespace BQ4_PB

theorem length_eq_sum {K : ℕ} (l : List (Fin K × ℝ)) :
    l.length = ∑ k : Fin K, (l.filter (fun q => q.1 = k)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have : ∀ k : Fin K, ((a :: l).filter (fun q => q.1 = k)).length =
        (if a.1 = k then 1 else 0) + (l.filter (fun q => q.1 = k)).length := by
      intro k
      rw [List.filter_cons]
      split_ifs with h1 h2 h2 <;> simp_all <;> omega
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, ← ih,
      Finset.sum_ite_eq]
    simp [Nat.add_comm]

theorem routing_sum_le {K : ℕ} {Ω : Type} (U : Primitives K Ω) (ω : Ω) (l : Fin K) (n : ℕ) :
    ∑ k : Fin K, routingCount U ω l k n ≤ n := by
  unfold routingCount
  rw [← Finset.card_biUnion]
  · calc _ ≤ (Finset.range n).card := Finset.card_le_card (by
            intro i hi
            simp only [Finset.mem_biUnion, Finset.mem_filter] at hi
            obtain ⟨_, _, hi, _⟩ := hi
            exact hi)
      _ = n := Finset.card_range n
  · intro k _ k' _ hkk'
    refine Finset.disjoint_filter.2 (fun i _ h1 h2 => hkk' ?_)
    rw [h1] at h2
    have := Nat.cast_injective (R := ℝ) h2
    exact Fin.ext (by omega)

theorem integral_r_le {K : ℕ} (f : ℝ → RawState K) {J : ℕ} (p : Parameters K J)
    (hv : ∀ s, ValidState p (f s)) (k : Fin K) (t : ℝ) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, (f s).r k ≤ t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
    (f := fun s => (f s).r k) (fun s _ => by
      have := (hv s).2.2.2.1 k
      split_ifs at this with h0
      · rw [this.2]; simp
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.2.1, this.2.2])
  rw [sub_zero, abs_of_nonneg ht, one_mul] at h
  exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using h)

end BQ4_PB

theorem solution {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQ : QNEquations N x ω)
    (t : ℝ) (ht : 0 ≤ t) :
    ((stateAt N x ω t).jobs.length : ℝ≥0∞) ≤ ((N.coordinates x).val.jobs.length : ℝ≥0∞) +
        ∑ k, (if 0 < N.parameters.data.lam k then
          1 + renewalCount (fun i => N.primitives.draw 0 k i ω) t else 0) ∧
    (∀ k, ENNReal.ofReal |(stateAt N x ω t).u k| ≤
        ENNReal.ofReal ((N.coordinates x).val.u k - t) +
          renewalMax (fun i => N.primitives.draw 0 k i ω) t) ∧
    (∀ k, ENNReal.ofReal |(stateAt N x ω t).v k| ≤
        (if departedAt N x ω t k = 0 then ENNReal.ofReal ((N.coordinates x).val.v k) else 0) +
          renewalMax (fun i => N.primitives.draw 1 k i ω) t) := by
  have hQt := hQ.2 t ht
  have hvx : ValidState N.parameters (N.coordinates x).val := (N.coordinates x).property
  have hvs : ∀ s, ValidState N.parameters (stateAt N x ω s) := fun s =>
    (N.coordinates (N.process.path x (Real.toNNReal s) ω)).property
  have hT : (networkPaths N x ω).T t = fun k => ∫ s in (0:ℝ)..t, (stateAt N x ω s).r k := rfl

  have hE : ∀ k, ((externalAt N x ω t k : ℕ) : ℝ≥0∞) ≤
      (if 0 < N.parameters.data.lam k then
          1 + renewalCount (fun i => N.primitives.draw 0 k i ω) t else 0) := by
    intro k
    by_cases hk : 0 < N.parameters.data.lam k
    · rw [if_pos hk]
      obtain ⟨hle, -, -⟩ := (hQt k).2.1 hk
      have hu0 : 0 < (N.coordinates x).val.u k := by
        have := hvx.2.2.1 k; rw [if_pos hk] at this; exact this
      rcases Nat.eq_zero_or_eq_succ_pred (externalAt N x ω t k) with h0 | h0
      · rw [h0]; simp
      · set e := (externalAt N x ω t k).pred
        rw [h0] at hle ⊢
        simp only [arrivalEpoch, Nat.succ_ne_zero, if_false, Nat.succ_sub_one] at hle
        have hsum : ∑ i ∈ Finset.range e, N.primitives.draw 0 k i ω ≤ t := by linarith
        have : (e : ℝ≥0∞) ≤ renewalCount (fun i => N.primitives.draw 0 k i ω) t := by
          unfold renewalCount
          refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range e))
          rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞))]
          · simp
          · intro n hn
            rw [if_pos]
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.2 (Finset.mem_range.1 hn)) ?_) hsum
            intro i _ _; exact (hg.1 k i hk).le
        rw [Nat.cast_succ, add_comm]
        gcongr
    · rw [if_neg hk, (hQt k).2.2.1 hk]; simp
  refine ⟨?_, ?_, ?_⟩
  · 
    have hsumZ : (∑ k, (queueCount (stateAt N x ω t) k : ℝ)) ≤
        ∑ k, (queueCount (N.coordinates x).val k : ℝ) + ∑ k, (externalAt N x ω t k : ℝ) := by
      rw [Finset.sum_congr rfl (fun k _ => (hQt k).1)]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hr : ∑ k, ∑ l, (routingCount N.primitives ω l k (departedAt N x ω t l) : ℝ) ≤
          ∑ l, (departedAt N x ω t l : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun l _ => ?_)
        exact_mod_cast BQ4_PB.routing_sum_le N.primitives ω l _
      linarith
    have hnat : (stateAt N x ω t).jobs.length ≤ (N.coordinates x).val.jobs.length +
        ∑ k, externalAt N x ω t k := by
      rw [BQ4_PB.length_eq_sum (stateAt N x ω t).jobs, BQ4_PB.length_eq_sum (N.coordinates x).val.jobs]
      have : ((∑ k, ((stateAt N x ω t).jobs.filter (fun q => q.1 = k)).length : ℕ) : ℝ) ≤
          ((∑ k, ((N.coordinates x).val.jobs.filter (fun q => q.1 = k)).length + ∑ k, externalAt N x ω t k : ℕ) : ℝ) := by
        push_cast; exact hsumZ
      exact_mod_cast this
    calc ((stateAt N x ω t).jobs.length : ℝ≥0∞)
        ≤ (((N.coordinates x).val.jobs.length + ∑ k, externalAt N x ω t k : ℕ) : ℝ≥0∞) := by exact_mod_cast hnat
      _ = ((N.coordinates x).val.jobs.length : ℝ≥0∞) + ∑ k, ((externalAt N x ω t k : ℕ) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ _ := add_le_add_right (Finset.sum_le_sum (fun k _ => hE k)) _
  · 
    intro k
    by_cases hk : 0 < N.parameters.data.lam k
    · obtain ⟨hle, hlt, hu⟩ := (hQt k).2.1 hk
      have hu0 : 0 < (N.coordinates x).val.u k := by
        have := hvx.2.2.1 k; rw [if_pos hk] at this; exact this
      have hpos : 0 < (stateAt N x ω t).u k := by rw [hu]; linarith
      rw [abs_of_pos hpos]
      rcases Nat.eq_zero_or_eq_succ_pred (externalAt N x ω t k) with h0 | h0
      · rw [h0] at hu
        simp only [arrivalEpoch, zero_add, one_ne_zero, if_false, Nat.sub_self,
          Finset.range_zero, Finset.sum_empty, add_zero] at hu
        rw [hu]; exact le_self_add
      · set e := (externalAt N x ω t k).pred
        rw [h0] at hu hle
        simp only [arrivalEpoch, Nat.succ_ne_zero, if_false, Nat.succ_sub_one,
          Nat.add_one_sub_one] at hu hle
        rw [Finset.sum_range_succ] at hu
        have hle2 : (stateAt N x ω t).u k ≤ N.primitives.draw 0 k e ω := by rw [hu]; linarith
        have hsum : ∑ i ∈ Finset.range e, N.primitives.draw 0 k i ω ≤ t := by linarith
        refine le_trans ?_ le_add_self
        refine le_trans (ENNReal.ofReal_le_ofReal hle2) ?_
        unfold renewalMax
        refine le_iSup_of_le e ?_
        rw [if_pos hsum]
    · have := (hvs t).2.2.1 k
      rw [if_neg hk] at this
      rw [this]; simp
  · 
    intro k
    by_cases hz : queueCount (stateAt N x ω t) k = 0
    · have := (hvs t).2.2.2.1 k
      rw [if_pos hz] at this
      rw [this.1]; simp
    · have hzp : 0 < queueCount (stateAt N x ω t) k := Nat.pos_of_ne_zero hz
      have hv := (hQt k).2.2.2.2.2 hzp
      have hbr := ((hQt k).2.2.2.1).1
      have hvpos : 0 < (stateAt N x ω t).v k := by
        have := (hvs t).2.2.2.1 k; rw [if_neg hz] at this; exact this.1
      have hTt : (networkPaths N x ω).T t k ≤ t := by
        rw [hT]; exact BQ4_PB.integral_r_le _ N.parameters hvs k t ht
      rw [abs_of_pos hvpos]
      set D := departedAt N x ω t k with hD
      set T := (networkPaths N x ω).T t k
      by_cases h0 : queueCount (N.coordinates x).val k = 0
      · simp only [cumulativeService, if_pos h0] at hv hbr
        rw [Finset.sum_range_succ] at hv
        have hle2 : (stateAt N x ω t).v k ≤ N.primitives.draw 1 k D ω := by rw [hv]; linarith
        refine le_trans ?_ le_add_self
        refine le_trans (ENNReal.ofReal_le_ofReal hle2) ?_
        unfold renewalMax
        exact le_iSup_of_le D (by rw [if_pos (by linarith)])
      · have hv0 : 0 < (N.coordinates x).val.v k := by
          have := hvx.2.2.2.1 k; rw [if_neg h0] at this; exact this.1
        rcases Nat.eq_zero_or_eq_succ_pred D with hd | hd
        · have hT0 : 0 ≤ T := by
            rw [show T = ∫ s in (0:ℝ)..t, (stateAt N x ω s).r k from rfl]
            refine intervalIntegral.integral_nonneg ht (fun s _ => ?_)
            have := (hvs s).2.2.2.1 k
            split_ifs at this
            · rw [this.2]
            · exact this.2.1
          simp only [cumulativeService, if_neg h0] at hv
          rw [hd] at hv
          simp only [zero_add, one_ne_zero, if_false, Nat.sub_self, Finset.range_zero,
            Finset.sum_empty, add_zero] at hv
          rw [if_pos hd]
          refine le_trans ?_ le_self_add
          exact ENNReal.ofReal_le_ofReal (by rw [hv]; linarith)
        · set d := D.pred
          simp only [cumulativeService, if_neg h0] at hv hbr
          rw [hd] at hv hbr
          simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.add_one_sub_one] at hv hbr
          rw [Finset.sum_range_succ] at hv
          have hle2 : (stateAt N x ω t).v k ≤ N.primitives.draw 1 k d ω := by rw [hv]; linarith
          have hsum : ∑ i ∈ Finset.range d, N.primitives.draw 1 k i ω ≤ t := by linarith
          refine le_trans ?_ le_add_self
          refine le_trans (ENNReal.ofReal_le_ofReal hle2) ?_
          unfold renewalMax
          exact le_iSup_of_le d (by rw [if_pos hsum])
