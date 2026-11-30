-- Prove2me | solution 1 for LeviBalancing.TripleBalancing.Supplement.randomized_dual_balancing_two_approximation
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:08.330932+00:00
-- url     : https://prove2.me/submissions/3bbf3d99-fac4-4af8-a5e0-e432890cceab

import Mathlib
import Definitions.hex_66.hex_97.Def_LeviBalancing_TripleBalancing_Supplement_Randomization

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open LeviBalancing
open LeviBalancing.TripleBalancing
open LeviBalancing.TripleBalancing.Supplement

open LeviBalancing.DualBalancing

/-- Theorem 4.2, pp. 295–296 (PDF 12–13), with the rule-definedness correction explained in
DISPROOF.md: the interpolant intersection must have a finite measurable selector at every
reached state. Zero holding rates and unbounded demands can otherwise leave no intersection.
The comparator is any feasible integer-order policy before the algorithm's CURRENT coin.
The order process itself is constructed, and its admissibility is part of the conclusion. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (I : Instance) (M : RandomizedInput Ω I)
    (r : RootSelector M) (hr : IsBalancingSelector M r)
    (P : ℤ → Ω → ℝ) (hP : IsFeasiblePolicy I M.pre P)
    (hP_integer : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) → ∀ ω, ∃ n : ℕ, P s ω = (n : ℝ)) :
    IsFeasiblePolicy I M.post (randomizedPolicy M r) ∧
    (∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) → ∀ ω,
      ∃ n : ℕ, randomizedPolicy M r s ω = (n : ℝ)) ∧
    expectedCost I M.μ M.process.D (randomizedPolicy M r) ≤
      2 * expectedCost I M.μ M.process.D P ∧
    expectedFullCost I M.μ M.process.D (randomizedPolicy M r) ≤
      2 * expectedFullCost I M.μ M.process.D P := by
        -- pathwise part
        obtain ⟨Xt, hXt⟩ : ∃ Xt : (ℤ → ℝ) → ℤ → ℝ, ∀ Q t, Xt Q t =
            I.ni0 + ∑ j ∈ Finset.Ico (1 - (I.L : ℤ)) t, order I Q j := ⟨_, fun _ _ => rfl⟩
        have Xt_succ : ∀ (Q : ℤ → ℝ) (t : ℤ), 1 ≤ t → Xt Q (t + 1) = Xt Q t + Q t := by
          intro Q t ht
          have h1 : Finset.Ico (1 - (I.L : ℤ)) (t + 1) = insert t (Finset.Ico (1 - (I.L : ℤ)) t) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hXt, hXt, h1, Finset.sum_insert (by simp)]
          have : order I Q t = Q t := by simp [order]; omega
          rw [this]; ring
        have Xt_one : ∀ Q : ℤ → ℝ, Xt Q 1 = startingPosition I := by
          intro Q
          rw [hXt, startingPosition]
          congr 1
          refine Finset.sum_congr ?_ ?_
          · ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            simp [order, hj.2]
        have inv_eq : ∀ (d Q : ℤ → ℝ) (t : ℤ), invPosition I d Q t = Xt Q t - cumDemand d 1 (t - 1) := by
          intro d Q t; rw [hXt]; rfl
        have cum_split : ∀ (d : ℤ → ℝ) (t j : ℤ), 1 ≤ t → t ≤ j + 1 →
            cumDemand d 1 j = cumDemand d 1 (t - 1) + cumDemand d t j := by
          intro d t j h1 h2
          unfold cumDemand
          have e : Finset.Icc (max 1 1) j = Finset.Icc (max 1 1) (t-1) ∪ Finset.Icc (max t 1) j := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          rw [e, Finset.sum_union]
          rw [Finset.disjoint_left]
          intro i; simp only [Finset.mem_Icc]; omega
        have cum_succ : ∀ (d : ℤ → ℝ) (t : ℤ), 1 ≤ t → cumDemand d 1 t = cumDemand d 1 (t-1) + d t := by
          intro d t h
          rw [cum_split d t t h (by omega)]
          congr 1
          unfold cumDemand
          rw [max_eq_left h]; simp
        have hold_eq : ∀ (d Q : ℤ → ℝ) (t : ℤ), 1 ≤ t → 0 ≤ Q t →
            marginalHolding I d Q t = ∑ j ∈ Finset.Icc (t + I.L) (I.T : ℤ),
              I.h j * (max (Xt Q (t+1) - cumDemand d 1 j) 0 - max (Xt Q t - cumDemand d 1 j) 0) := by
          intro d Q t ht hQ
          unfold marginalHolding
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [Finset.mem_Icc] at hj
          congr 1
          have ho : order I Q t = Q t := by simp [order]; omega
          rw [ho, inv_eq, Xt_succ Q t ht, cum_split d t j ht (by omega)]
          generalize Xt Q t = a
          generalize cumDemand d 1 (t-1) = b
          generalize cumDemand d t j = c
          generalize Q t = q at *
          rcases le_total (c - (a - b)) 0 with h | h
          · rw [max_eq_right h, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
          · rw [max_eq_left h, max_eq_right (a := a - (b+c)) (by linarith)]
            rw [sub_zero]; congr 1; ring
        have back_eq : ∀ (d Q : ℤ → ℝ) (t : ℤ), 1 ≤ t →
            marginalBacklog I d Q t =
              I.p (t + I.L) * max (cumDemand d 1 (t + I.L) - Xt Q (t+1)) 0 := by
          intro d Q t ht
          unfold marginalBacklog invPositionAfter
          have ho : order I Q t = Q t := by simp [order]; omega
          rw [ho, inv_eq, Xt_succ Q t ht, cum_split d t (t + I.L) ht (by omega)]
          congr 2; ring
        have net_eq : ∀ (d Q : ℤ → ℝ) (t : ℤ),
            netInventory I d Q t = Xt Q (t - I.L + 1) - cumDemand d 1 t := by
          intro d Q t
          rw [hXt]; unfold netInventory
          congr 3
        have Icc_succ : ∀ n : ℕ, Finset.Icc (1:ℤ) ((n + 1 : ℕ) : ℤ) =
            insert ((n:ℤ)+1) (Finset.Icc (1:ℤ) n) := by
          intro n; ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
        have telesc : ∀ (g : ℤ → ℝ) (n : ℕ),
            ∑ t ∈ Finset.Icc (1:ℤ) n, (g (t+1) - g t) = g (n+1) - g 1 := by
          intro g n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Icc_succ, Finset.sum_insert (by simp), ih]; push_cast; ring
        have telesc_le : ∀ (A : ℤ → Prop) [DecidablePred A] (g k : ℤ → ℝ) (n : ℕ), g 1 = k 1 →
            (∀ t : ℤ, 1 ≤ t → t ≤ n → g t ≤ g (t+1)) → (∀ t : ℤ, 1 ≤ t → t ≤ n → k t ≤ k (t+1)) →
            (∀ t : ℤ, 1 ≤ t → t ≤ n → A t → g (t+1) ≤ k (t+1)) →
            (∑ t ∈ Finset.Icc (1:ℤ) n, (if A t then (g (t+1) - g t) else 0) ≤ g (n+1) - g 1) ∧
            (∑ t ∈ Finset.Icc (1:ℤ) n, (if A t then (g (t+1) - g t) else 0) ≤ k (n+1) - k 1) := by
          intro A _ g k n h1
          induction n with
          | zero => intros; simp
          | succ n ih =>
            intro hg hk hA
            have ih := ih (fun t a b => hg t a (by push_cast; omega))
              (fun t a b => hk t a (by push_cast; omega)) (fun t a b => hA t a (by push_cast; omega))
            rw [Icc_succ, Finset.sum_insert (by simp)]
            have g1 := hg (n+1) (by omega) (by push_cast; omega)
            have k1 := hk (n+1) (by omega) (by push_cast; omega)
            have a1 := hA (n+1) (by omega) (by push_cast; omega)
            push_cast
            split_ifs with hh
            · have := a1 hh
              constructor <;> linarith [ih.1, ih.2]
            · constructor <;> linarith [ih.1, ih.2]
        have swap : ∀ f : ℤ → ℤ → ℝ, ∑ t ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L),
            ∑ j ∈ Finset.Icc (t + I.L) (I.T:ℤ), f t j =
            ∑ j ∈ Finset.Icc (1 + (I.L:ℤ)) (I.T:ℤ), ∑ t ∈ Finset.Icc (1:ℤ) (j - I.L), f t j := by
          intro f
          refine Finset.sum_comm' ?_
          intro t j; simp only [Finset.mem_Icc]; omega
        have Xt_mono : ∀ (Q : ℤ → ℝ), (∀ t : ℤ, 1 ≤ t → t ≤ (I.T : ℤ) → 0 ≤ Q t) → ∀ (c : ℝ) (t : ℤ),
            1 ≤ t → t ≤ I.T → max (Xt Q t - c) 0 ≤ max (Xt Q (t+1) - c) 0 := by
          intro Q hQ c t h1 h2
          rw [Xt_succ Q t h1]
          have := hQ t h1 h2
          exact max_le_max (by linarith) le_rfl
        -- Lemma 4.2
        have lem42 : ∀ (d qB qP : ℤ → ℝ) (A : ℤ → Prop) [DecidablePred A],
            (∀ t : ℤ, 1 ≤ t → t ≤ (I.T : ℤ) → 0 ≤ qB t) → (∀ t : ℤ, 1 ≤ t → t ≤ (I.T : ℤ) → 0 ≤ qP t) →
            (∀ t : ℤ, 1 ≤ t → t ≤ (I.T : ℤ) - I.L → A t → Xt qB (t+1) ≤ Xt qP (t+1)) →
            ∑ t ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L), (if A t then marginalHolding I d qB t else 0) ≤
            ∑ t ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L), marginalHolding I d qP t := by
          intro d qB qP A _ hB hP' hA
          have e1 : ∀ t ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L),
              (if A t then marginalHolding I d qB t else 0) = ∑ j ∈ Finset.Icc (t + I.L) (I.T : ℤ),
              I.h j * (if A t then (max (Xt qB (t+1) - cumDemand d 1 j) 0 - max (Xt qB t - cumDemand d 1 j) 0) else 0) := by
            intro t ht
            simp only [Finset.mem_Icc] at ht
            split_ifs with h
            · exact hold_eq d qB t ht.1 (hB t ht.1 (by omega))
            · simp
          have e2 : ∀ t ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L), marginalHolding I d qP t = ∑ j ∈ Finset.Icc (t + I.L) (I.T : ℤ),
              I.h j * (max (Xt qP (t+1) - cumDemand d 1 j) 0 - max (Xt qP t - cumDemand d 1 j) 0) := by
            intro t ht
            simp only [Finset.mem_Icc] at ht
            exact hold_eq d qP t ht.1 (hP' t ht.1 (by omega))
          rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, swap, swap]
          refine Finset.sum_le_sum ?_
          intro j hj
          simp only [Finset.mem_Icc] at hj
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (I.h_nonneg j (by omega) (by omega))
          obtain ⟨n, hn⟩ : ∃ n : ℕ, (j - I.L : ℤ) = n := ⟨(j - I.L).toNat, by omega⟩
          rw [hn]
          have T1 := telesc_le A (fun t => max (Xt qB t - cumDemand d 1 j) 0)
            (fun t => max (Xt qP t - cumDemand d 1 j) 0) n (by simp [Xt_one])
            (fun t a b => Xt_mono qB hB _ t a (by omega)) (fun t a b => Xt_mono qP hP' _ t a (by omega))
            (fun t a b h => max_le_max (by have := hA t a (by omega) h; linarith) le_rfl)
          have T2 := telesc (fun t => max (Xt qP t - cumDemand d 1 j) 0) n
          calc _ ≤ _ := T1.2
            _ = _ := T2.symm
        -- Lemma 4.3
        have lem43 : ∀ (d qB qP : ℤ → ℝ) (t : ℤ), 1 ≤ t → t ≤ (I.T : ℤ) - I.L →
            Xt qP (t+1) ≤ Xt qB (t+1) → marginalBacklog I d qB t ≤ marginalBacklog I d qP t := by
          intro d qB qP t h1 h2 h
          rw [back_eq d qB t h1, back_eq d qP t h1]
          exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (I.p_nonneg _ (by omega) (by omega))
        have hold_nonneg : ∀ (d Q : ℤ → ℝ) (t : ℤ), 1 ≤ t → 0 ≤ marginalHolding I d Q t := by
          intro d Q t h1
          refine Finset.sum_nonneg ?_
          intro j hj
          simp only [Finset.mem_Icc] at hj
          exact mul_nonneg (I.h_nonneg j (by omega) (by omega)) (le_max_right _ _)
        have back_nonneg : ∀ (d Q : ℤ → ℝ) (t : ℤ), 1 ≤ t → t ≤ (I.T : ℤ) - I.L → 0 ≤ marginalBacklog I d Q t := by
          intro d Q t h1 h2
          exact mul_nonneg (I.p_nonneg _ (by omega) (by omega)) (le_max_right _ _)
        -- decomposition
        obtain ⟨K, hK⟩ : ∃ K : (ℤ → ℝ) → ℝ, ∀ d, K d =
            ∑ j ∈ (Finset.Icc (1:ℤ) (I.T:ℤ)).filter (fun j => j ≤ (I.L:ℤ)), periodCost I d (fun _ => 0) j +
            ∑ j ∈ Finset.Icc (1 + (I.L:ℤ)) (I.T:ℤ), I.h j * max (startingPosition I - cumDemand d 1 j) 0 :=
          ⟨_, fun _ => rfl⟩
        have K_nonneg : ∀ d, 0 ≤ K d := by
          intro d
          rw [hK]
          refine add_nonneg (Finset.sum_nonneg ?_) (Finset.sum_nonneg ?_)
          · intro j hj
            simp only [Finset.mem_Icc, Finset.mem_filter] at hj
            exact add_nonneg (mul_nonneg (I.h_nonneg j (by omega) (by omega)) (le_max_right _ _))
              (mul_nonneg (I.p_nonneg j (by omega) (by omega)) (le_max_right _ _))
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            exact mul_nonneg (I.h_nonneg j (by omega) (by omega)) (le_max_right _ _)
        have full_eq : ∀ (d Q : ℤ → ℝ), (∀ t : ℤ, 1 ≤ t → t ≤ (I.T : ℤ) → 0 ≤ Q t) →
            ∑ t ∈ Finset.Icc (1:ℤ) (I.T:ℤ), periodCost I d Q t = K d + marginalCost I d Q := by
          intro d Q hQ
          have hf : (Finset.Icc (1:ℤ) (I.T:ℤ)).filter (fun j => ¬ j ≤ (I.L:ℤ)) =
              Finset.Icc (1 + (I.L:ℤ)) (I.T:ℤ) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (1:ℤ) (I.T:ℤ)) (fun j => j ≤ (I.L:ℤ)), hf, hK]
          have e0 : ∑ j ∈ (Finset.Icc (1:ℤ) (I.T:ℤ)).filter (fun j => j ≤ (I.L:ℤ)), periodCost I d Q j =
              ∑ j ∈ (Finset.Icc (1:ℤ) (I.T:ℤ)).filter (fun j => j ≤ (I.L:ℤ)), periodCost I d (fun _ => 0) j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp only [Finset.mem_Icc, Finset.mem_filter] at hj
            have : netInventory I d Q j = netInventory I d (fun _ => 0) j := by
              unfold netInventory
              congr 2
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp only [Finset.mem_Icc] at hi
              have : i ≤ 0 := by omega
              simp [order, this]
            unfold periodCost
            rw [this]
          rw [e0, add_assoc]
          congr 1
          unfold marginalCost
          rw [Finset.sum_add_distrib]
          have e2 : ∀ t ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L), marginalHolding I d Q t = ∑ j ∈ Finset.Icc (t + I.L) (I.T : ℤ),
              I.h j * (max (Xt Q (t+1) - cumDemand d 1 j) 0 - max (Xt Q t - cumDemand d 1 j) 0) := by
            intro t ht
            simp only [Finset.mem_Icc] at ht
            exact hold_eq d Q t ht.1 (hQ t ht.1 (by omega))
          rw [Finset.sum_congr rfl e2, swap]
          have e3 : ∑ t ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L), marginalBacklog I d Q t =
              ∑ j ∈ Finset.Icc (1 + (I.L:ℤ)) (I.T:ℤ), I.p j * max (cumDemand d 1 j - Xt Q (j - I.L + 1)) 0 := by
            refine Finset.sum_nbij' (fun t => t + I.L) (fun j => j - I.L) ?_ ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_Icc] at *; omega
            · intro t ht; simp only [Finset.mem_Icc] at *; omega
            · intro t ht; simp
            · intro t ht; simp
            · intro t ht
              simp only [Finset.mem_Icc] at ht
              rw [back_eq d Q t ht.1]
              simp
          rw [e3, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [Finset.mem_Icc] at hj
          obtain ⟨n, hn⟩ : ∃ n : ℕ, (j - I.L : ℤ) = n := ⟨(j - I.L).toNat, by omega⟩
          rw [← Finset.mul_sum, hn, telesc (fun t => max (Xt Q t - cumDemand d 1 j) 0) n]
          unfold periodCost
          rw [net_eq, hn, Xt_one, neg_sub]
          ring
        -- measure part
        have := M.probability
        have rounded_meas : Measurable (fun p : ℝ × ℝ => roundedOrder p.1 p.2) := by
          unfold roundedOrder
          have h1 : Measurable (fun p : ℝ × ℝ => ((⌊p.1⌋ : ℤ) : ℝ)) :=
            (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp measurable_fst)
          exact Measurable.ite (measurableSet_lt measurable_snd ((h1.add_const 1).sub measurable_fst))
            h1 (h1.add_const 1)
        have rounded_lo : ∀ q u : ℝ, ((⌊q⌋ : ℤ) : ℝ) ≤ roundedOrder q u := by
          intro q u; simp only [roundedOrder]; split_ifs <;> linarith
        have rounded_hi : ∀ q u : ℝ, roundedOrder q u ≤ ((⌊q⌋ : ℤ) : ℝ) + 1 := by
          intro q u; simp only [roundedOrder]; split_ifs <;> linarith
        have rounded_nat : ∀ q u : ℝ, 0 ≤ q → ∃ n : ℕ, roundedOrder q u = n := by
          intro q u hq
          have h0 : 0 ≤ ⌊q⌋ := Int.floor_nonneg.mpr hq
          obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
          simp only [roundedOrder, hn]
          split_ifs
          · exact ⟨n, by simp⟩
          · exact ⟨n + 1, by simp⟩
        have pol_in : ∀ (s : ℤ) (ω : Ω), 1 ≤ s → s ≤ (I.T : ℤ) - I.L → randomizedPolicy M r s ω =
            roundedOrder (r.root s ω (roundingState M r (s - 1).toNat ω)) (M.coin s ω) := by
          intro s ω h1 h2; simp only [randomizedPolicy]; rw [if_pos ⟨h1, h2⟩]
        have pol_nat : ∀ (s : ℤ) (ω : Ω), ∃ n : ℕ, randomizedPolicy M r s ω = n := by
          intro s ω
          by_cases h : 1 ≤ s ∧ s ≤ (I.T : ℤ) - I.L
          · rw [pol_in s ω h.1 h.2]; exact rounded_nat _ _ (r.nonneg _ _ _)
          · exact ⟨0, by simp [randomizedPolicy, h]⟩
        have pol_nonneg : ∀ (s : ℤ) (ω : Ω), 0 ≤ randomizedPolicy M r s ω := by
          intro s ω; obtain ⟨n, hn⟩ := pol_nat s ω; rw [hn]; positivity
        have order_meas : ∀ (s : ℤ) (x : Ω → ℝ), Measurable[M.pre s] x →
            Measurable[M.pre s] (fun ω => r.root s ω (x ω)) := by
          intro s x hx
          exact (r.measurable s).comp (Measurable.prodMk (@measurable_id Ω (M.pre s)) hx)
        have rorder_meas : ∀ (s : ℤ) (x : Ω → ℝ), Measurable[M.pre s] x →
            Measurable[M.post s] (fun ω => roundedOrder (r.root s ω (x ω)) (M.coin s ω)) := by
          intro s x hx
          exact rounded_meas.comp (Measurable.prodMk ((order_meas s x hx).mono (M.pre_post s) le_rfl)
            (M.coin_measurable s))
        have state_meas : ∀ n : ℕ, (n : ℤ) ≤ I.T → Measurable[M.pre ((n : ℤ) + 1)] (roundingState M r n) := by
          intro n
          induction n with
          | zero => intro _; exact measurable_const
          | succ n ih =>
            intro hn
            push_cast at hn ⊢
            have hx := ih (by omega)
            have hD := M.process.measurable ((n:ℤ)+1) (by omega) (by omega)
            have hx' : Measurable[M.pre ((n : ℤ) + 1 + 1)] (roundingState M r n) :=
              hx.mono (M.pre.mono (by omega)) le_rfl
            have ho : Measurable[M.pre ((n : ℤ) + 1 + 1)] (fun ω => if (n:ℤ)+1 ≤ (I.T : ℤ) - I.L then
                roundedOrder (r.root ((n:ℤ)+1) ω (roundingState M r n ω)) (M.coin ((n:ℤ)+1) ω) else 0) := by
              by_cases h : (n:ℤ)+1 ≤ (I.T : ℤ) - I.L
              · simp only [h, if_true]
                exact (rorder_meas _ _ hx).mono (M.post_next _) le_rfl
              · simp only [h, if_false]; exact measurable_const
            exact (hx'.add ho).sub hD
        have st_meas : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) →
            Measurable[M.pre s] (roundingState M r (s - 1).toNat) := by
          intro s h1 h2
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = (n:ℤ) + 1 := ⟨(s-1).toNat, by omega⟩
          have : ((n:ℤ) + 1 - 1).toNat = n := by omega
          rw [this]
          exact state_meas n (by omega)
        have feas : IsFeasiblePolicy I M.post (randomizedPolicy M r) := by
          refine ⟨fun t _ _ ω => pol_nonneg t ω, ?_⟩
          intro t h1 h2
          by_cases h : t ≤ (I.T : ℤ) - I.L
          · have : randomizedPolicy M r t = fun ω => roundedOrder
                (r.root t ω (roundingState M r (t - 1).toNat ω)) (M.coin t ω) := by
              funext ω; exact pol_in t ω h1 h
            rw [this]
            exact rorder_meas t _ (st_meas t h1 h2)
          · have : randomizedPolicy M r t = fun ω => 0 := by
              funext ω; simp [randomizedPolicy, h]
            rw [this]; exact measurable_const
        have state_eq : ∀ (n : ℕ) (ω : Ω), roundingState M r n ω =
            invPosition I (fun j => M.process.D j ω) (fun j => randomizedPolicy M r j ω) ((n:ℤ)+1) := by
          intro n ω
          induction n with
          | zero =>
            rw [inv_eq]; simp [Xt_one, cumDemand, roundingState]
          | succ n ih =>
            rw [inv_eq] at ih ⊢
            push_cast
            rw [Xt_succ _ _ (by omega)]
            have e : (n:ℤ) + 1 + 1 - 1 = n + 1 := by ring
            have e' : (n:ℤ) + 1 - 1 = n := by ring
            rw [e, cum_succ _ ((n:ℤ)+1) (by omega)]
            have e2 : randomizedPolicy M r ((n:ℤ)+1) ω = if (n:ℤ)+1 ≤ (I.T : ℤ) - I.L then
                roundedOrder (r.root ((n:ℤ)+1) ω (roundingState M r n ω)) (M.coin ((n:ℤ)+1) ω) else 0 := by
              unfold randomizedPolicy
              rw [e', Int.toNat_natCast]
              have : (1:ℤ) ≤ n + 1 := by omega
              simp only [this, true_and]
            have e3 : roundingState M r (n+1) ω = roundingState M r n ω + (if (n:ℤ)+1 ≤ (I.T : ℤ) - I.L then
                roundedOrder (r.root ((n:ℤ)+1) ω (roundingState M r n ω)) (M.coin ((n:ℤ)+1) ω) else 0)
                - M.process.D ((n:ℤ)+1) ω := rfl
            rw [e3, ← e2, ih]
            ring
        have st_eq : ∀ (s : ℤ) (ω : Ω), 1 ≤ s → roundingState M r (s-1).toNat ω =
            invPosition I (fun j => M.process.D j ω) (fun j => randomizedPolicy M r j ω) s := by
          intro s ω h1
          rw [state_eq]; congr 1; omega
        -- evaluation of decision costs
        have dec_inv : ∀ (d : ℤ → ℝ) (s : ℤ) (x q : ℝ), 1 ≤ s →
            invPosition (decisionInstance I d s x) d (fun j => if j = s then q else 0) s = x := by
          intro d s x q h1
          unfold invPosition
          have : ∑ j ∈ Finset.Ico (1 - ((decisionInstance I d s x).L : ℤ)) s,
              order (decisionInstance I d s x) (fun j => if j = s then q else 0) j = 0 := by
            refine Finset.sum_eq_zero ?_
            intro j hj
            simp only [Finset.mem_Ico] at hj
            have : j ≠ s := by omega
            simp [order, decisionInstance, this]
          rw [this]; simp [decisionInstance]
        have dec_ord : ∀ (d : ℤ → ℝ) (s : ℤ) (x q : ℝ), 1 ≤ s →
            order (decisionInstance I d s x) (fun j => if j = s then q else 0) s = q := by
          intro d s x q h1
          have : ¬ s ≤ 0 := by omega
          simp [order, this]
        have holdAt_eq : ∀ (d : ℤ → ℝ) (s : ℤ) (x q : ℝ), 1 ≤ s → holdingAt I d s x q =
            ∑ j ∈ Finset.Icc (s + I.L) (I.T : ℤ), I.h j * max (q - max (cumDemand d s j - x) 0) 0 := by
          intro d s x q h1
          unfold holdingAt marginalHolding
          rw [dec_inv d s x q h1, dec_ord d s x q h1]; rfl
        have backAt_eq : ∀ (d : ℤ → ℝ) (s : ℤ) (x q : ℝ), 1 ≤ s → backlogAt I d s x q =
            I.p (s + I.L) * max (cumDemand d s (s + I.L) - (x + q)) 0 := by
          intro d s x q h1
          unfold backlogAt marginalBacklog invPositionAfter
          rw [dec_inv d s x q h1, dec_ord d s x q h1]; rfl
        obtain ⟨path, hpath⟩ : ∃ path : Ω → ℤ → ℝ, ∀ ω, path ω =
          fun j => if 1 ≤ j ∧ j ≤ (I.T : ℤ) then M.process.D j ω else 0 := ⟨_, fun _ => rfl⟩
        have path_cum : ∀ (ω : Ω) (s j : ℤ), j ≤ (I.T:ℤ) →
            cumDemand (path ω) s j = cumDemand (fun j => M.process.D j ω) s j := by
          intro ω s j hj
          unfold cumDemand
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp only [Finset.mem_Icc] at hi
          rw [hpath]
          have h : 1 ≤ i ∧ i ≤ (I.T:ℤ) := by omega
          simp [h]
        have D_meas : ∀ j : ℤ, 1 ≤ j → j ≤ (I.T : ℤ) → Measurable (M.process.D j) := by
          intro j h1 h2
          exact (M.process.measurable j h1 h2).mono (M.pre.le _) le_rfl
        have path_meas : Measurable path := by
          refine measurable_pi_iff.mpr ?_
          intro j
          simp only [hpath]
          by_cases h : 1 ≤ j ∧ j ≤ (I.T:ℤ)
          · simp only [h, and_self, if_true]; exact D_meas j h.1 h.2
          · simp only [h, if_false]; exact measurable_const
        have cum_meas : ∀ s j : ℤ, Measurable (fun d : ℤ → ℝ => cumDemand d s j) := by
          intro s j
          unfold cumDemand
          exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
        have coin_meas : ∀ s, Measurable (M.coin s) := fun s =>
          (M.coin_measurable s).mono (M.post.le s) le_rfl
        have hold_B : ∀ (s : ℤ) (ω : Ω), 1 ≤ s →
            marginalHolding I (fun j => M.process.D j ω) (fun j => randomizedPolicy M r j ω) s =
            holdingAt I (path ω) s (roundingState M r (s-1).toNat ω) (randomizedPolicy M r s ω) := by
          intro s ω h1
          rw [holdAt_eq _ _ _ _ h1, st_eq s ω h1]
          unfold marginalHolding
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [Finset.mem_Icc] at hj
          rw [path_cum ω s j hj.2]
          have : ¬ s ≤ 0 := by omega
          simp [order, this]
        have back_B : ∀ (s : ℤ) (ω : Ω), 1 ≤ s → s ≤ (I.T:ℤ) - I.L →
            marginalBacklog I (fun j => M.process.D j ω) (fun j => randomizedPolicy M r j ω) s =
            backlogAt I (path ω) s (roundingState M r (s-1).toNat ω) (randomizedPolicy M r s ω) := by
          intro s ω h1 h2
          rw [backAt_eq _ _ _ _ h1, st_eq s ω h1, path_cum ω s _ (by omega)]
          unfold marginalBacklog invPositionAfter
          have : ¬ s ≤ 0 := by omega
          simp [order, this]
        -- uniform rounding
        obtain ⟨U, hU⟩ : ∃ U : Measure ℝ, U = volume.restrict (Set.Ico (0 : ℝ) 1) := ⟨_, rfl⟩
        have hUp : IsProbabilityMeasure U := ⟨by rw [hU]; simp⟩
        have interp : ∀ (ν : Measure (ℤ → ℝ)) [IsProbabilityMeasure ν] (g : (ℤ → ℝ) → ℝ → ℝ≥0∞),
            Measurable (fun p : (ℤ → ℝ) × ℝ => g p.1 p.2) → ∀ q : ℝ,
            ∫⁻ y, g y.1 (roundedOrder q y.2) ∂(ν.prod U) =
              integerInterpolation (fun q => ∫⁻ d, g d q ∂ν) q := by
          intro ν _ g hg q
          have hm : Measurable (fun y : (ℤ → ℝ) × ℝ => g y.1 (roundedOrder q y.2)) :=
            hg.comp (measurable_fst.prodMk (rounded_meas.comp (measurable_const.prodMk measurable_snd)))
          rw [lintegral_prod_symm _ hm.aemeasurable]
          simp only
          generalize hf : (fun q => ∫⁻ d, g d q ∂ν) = f
          have hf' : ∀ q, ∫⁻ d, g d q ∂ν = f q := fun q => congrFun hf q
          simp only [hf', hU]
          have h1 := Int.floor_le q
          have h2 := Int.lt_floor_add_one q
          have hs : Set.Ico (0:ℝ) 1 = Set.Ico 0 ((⌊q⌋:ℝ) + 1 - q) ∪ Set.Ico ((⌊q⌋:ℝ) + 1 - q) 1 :=
            (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
          rw [hs, lintegral_union measurableSet_Ico (Set.Ico_disjoint_Ico_same)]
          have e1 : ∫⁻ u in Set.Ico 0 ((⌊q⌋:ℝ) + 1 - q), f (roundedOrder q u) =
              ∫⁻ u in Set.Ico 0 ((⌊q⌋:ℝ) + 1 - q), f (⌊q⌋:ℝ) := by
            refine setLIntegral_congr_fun measurableSet_Ico ?_
            intro u hu
            simp only [roundedOrder]; rw [if_pos hu.2]
          have e2 : ∫⁻ u in Set.Ico ((⌊q⌋:ℝ) + 1 - q) 1, f (roundedOrder q u) =
              ∫⁻ u in Set.Ico ((⌊q⌋:ℝ) + 1 - q) 1, f ((⌊q⌋:ℝ) + 1) := by
            refine setLIntegral_congr_fun measurableSet_Ico ?_
            intro u hu
            simp only [roundedOrder]; rw [if_neg (not_lt.mpr hu.1)]
          rw [e1, e2, setLIntegral_const, setLIntegral_const, Real.volume_Ico, Real.volume_Ico]
          simp only [integerInterpolation]
          rw [mul_comm, mul_comm (f ((⌊q⌋:ℝ) + 1))]
          congr 3 <;> ring
        -- disintegration
        have gen : ∀ (α : Type _) [MeasurableSpace α] (f : Ω → α) (κ1 : α → Measure (ℤ → ℝ)),
            (∀ a, IsProbabilityMeasure (κ1 a)) →
            (∀ A : Set (ℤ → ℝ), MeasurableSet A → Measurable (fun a => κ1 a A)) →
            ∀ Z : Ω → (ℤ → ℝ) × ℝ, Measurable f → Measurable Z →
            (∀ (A : Set α) (C : Set ((ℤ → ℝ) × ℝ)), MeasurableSet A → MeasurableSet C →
              M.μ (f ⁻¹' A ∩ Z ⁻¹' C) = ∫⁻ ω in f ⁻¹' A, ((κ1 (f ω)).prod U) C ∂M.μ) →
            ∀ F : α × ((ℤ → ℝ) × ℝ) → ℝ≥0∞, Measurable F →
            ∫⁻ ω, F (f ω, Z ω) ∂M.μ = ∫⁻ ω, ∫⁻ y, F (f ω, y) ∂((κ1 (f ω)).prod U) ∂M.μ := by
          intro α _ f κ1 hprob hκ Z hf hZ H F hF
          let κ2 : Kernel α (ℤ → ℝ) := ⟨κ1, Measure.measurable_of_measurable_coe _ hκ⟩
          have : IsMarkovKernel κ2 := ⟨hprob⟩
          let κ : Kernel α ((ℤ → ℝ) × ℝ) := κ2 ×ₖ (Kernel.const α U)
          have hκa : ∀ a, κ a = (κ1 a).prod U := by
            intro a
            show (κ2 ×ₖ (Kernel.const α U)) a = _
            rw [Kernel.prod_apply, Kernel.const_apply]; rfl
          have e : M.μ.map (fun ω => (f ω, Z ω)) = (M.μ.map f) ⊗ₘ κ := by
            have : IsProbabilityMeasure (M.μ.map (fun ω => (f ω, Z ω))) :=
              Measure.isProbabilityMeasure_map (hf.prodMk hZ).aemeasurable
            refine Measure.ext_prod ?_
            intro A C hA hC
            rw [Measure.map_apply (hf.prodMk hZ) (hA.prod hC), Measure.compProd_apply_prod hA hC,
              setLIntegral_map hA (κ.measurable_coe hC) hf]
            simp only [hκa]
            exact H A C hA hC
          have e2 : ∫⁻ ω, F (f ω, Z ω) ∂M.μ = ∫⁻ z, F z ∂(M.μ.map (fun ω => (f ω, Z ω))) :=
            (lintegral_map hF (hf.prodMk hZ)).symm
          rw [e2, e, Measure.lintegral_compProd hF, lintegral_map (hF.lintegral_kernel_prod_right') hf]
          simp only [hκa]
        have disint : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) → ∀ F : Ω × ((ℤ → ℝ) × ℝ) → ℝ≥0∞,
            @Measurable (Ω × ((ℤ → ℝ) × ℝ)) ℝ≥0∞ ((M.pre s).prod inferInstance) inferInstance F →
            ∫⁻ ω, F (ω, (path ω, M.coin s ω)) ∂M.μ =
              ∫⁻ ω, ∫⁻ y, F (ω, y) ∂((M.law s ω).prod U) ∂M.μ := by
          intro s h1 h2 F hF
          refine @gen Ω (M.pre s) id (fun ω => M.law s ω) (fun ω => (M.law_probability s).isProbabilityMeasure ω)
            (fun A hA => M.law_known s A hA) (fun ω => (path ω, M.coin s ω)) (measurable_id'' (M.pre.le s))
            (path_meas.prodMk (coin_meas s)) ?_ F hF
          intro A C hA hC
          have := M.joint_law s A C h1 h2 hA hC
          have hp : path = fun ω j => if 1 ≤ j ∧ j ≤ (I.T : ℤ) then M.process.D j ω else 0 := funext hpath
          simp only [hU, hp]
          exact this
        -- conditional evaluation of a decision cost
        have condcost : ∀ c : (ℤ → ℝ) → ℝ → ℝ → ℝ,
            Measurable (fun p : (ℤ → ℝ) × ℝ × ℝ => c p.1 p.2.1 p.2.2) →
            ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) - I.L → ∀ A : Set Ω, MeasurableSet[M.pre s] A →
            ∫⁻ ω in A, ENNReal.ofReal (c (path ω) (roundingState M r (s-1).toNat ω)
                (randomizedPolicy M r s ω)) ∂M.μ =
            ∫⁻ ω in A, integerInterpolation (fun q => ∫⁻ d, ENNReal.ofReal
                (c d (roundingState M r (s-1).toNat ω) q) ∂(M.law s ω))
                (r.root s ω (roundingState M r (s-1).toNat ω)) ∂M.μ := by
          intro c hc s h1 h2 A hA
          have hx := st_meas s h1 (by omega)
          have hq := order_meas s _ hx
          generalize hxx : roundingState M r (s-1).toNat = x at *
          have hA' := M.pre.le s _ hA
          obtain ⟨F, hF⟩ : ∃ F : Ω × ((ℤ → ℝ) × ℝ) → ℝ≥0∞, ∀ z, F z =
            A.indicator (fun _ => (1:ℝ≥0∞)) z.1 * ENNReal.ofReal (c z.2.1 (x z.1)
              (roundedOrder (r.root s z.1 (x z.1)) z.2.2)) := ⟨_, fun _ => rfl⟩
          have hFm : @Measurable (Ω × ((ℤ → ℝ) × ℝ)) ℝ≥0∞ ((M.pre s).prod inferInstance) inferInstance F := by
            have hfst : @Measurable (Ω × ((ℤ → ℝ) × ℝ)) Ω ((M.pre s).prod inferInstance) (M.pre s) Prod.fst :=
              @measurable_fst _ _ (M.pre s) _
            have hsnd : @Measurable (Ω × ((ℤ → ℝ) × ℝ)) ((ℤ → ℝ) × ℝ) ((M.pre s).prod inferInstance) _ Prod.snd :=
              @measurable_snd _ _ (M.pre s) _
            have hi : Measurable[M.pre s] (A.indicator (fun _ => (1:ℝ≥0∞))) :=
              Measurable.indicator (m := M.pre s) measurable_const hA
            have hrd := rounded_meas.comp ((hq.comp hfst).prodMk (measurable_snd.comp hsnd))
            have hcc := hc.comp ((measurable_fst.comp hsnd).prodMk ((hx.comp hfst).prodMk hrd))
            have := (hi.comp hfst).mul (ENNReal.measurable_ofReal.comp hcc)
            have hFe : F = _ := funext hF
            rw [hFe]
            exact this
          have D := disint s h1 (by omega) F hFm
          simp only [hF] at D
          rw [← lintegral_indicator hA', ← lintegral_indicator hA']
          have eL : ∀ ω, A.indicator (fun ω => ENNReal.ofReal (c (path ω) (x ω) (randomizedPolicy M r s ω))) ω =
              A.indicator (fun _ => (1:ℝ≥0∞)) ω * ENNReal.ofReal (c (path ω) (x ω)
              (roundedOrder (r.root s ω (x ω)) (M.coin s ω))) := by
            intro ω
            by_cases h : ω ∈ A
            · simp only [Set.indicator_of_mem h, one_mul]
              rw [pol_in s ω h1 h2, hxx]
            · simp [Set.indicator_of_notMem h]
          simp only [eL]
          rw [D]
          refine lintegral_congr ?_
          intro ω
          by_cases h : ω ∈ A
          · simp only [Set.indicator_of_mem h, one_mul]
            have := (M.law_probability s).isProbabilityMeasure ω
            exact interp (M.law s ω) (fun d q => ENNReal.ofReal (c d (x ω) q))
              (ENNReal.measurable_ofReal.comp (hc.comp (measurable_fst.prodMk
                (measurable_const.prodMk measurable_snd)))) _
          · simp [Set.indicator_of_notMem h]
        have holdAt_meas : ∀ s : ℤ, 1 ≤ s →
            Measurable (fun p : (ℤ → ℝ) × ℝ × ℝ => holdingAt I p.1 s p.2.1 p.2.2) := by
          intro s h1
          simp only [holdAt_eq _ s _ _ h1]
          refine Finset.measurable_sum _ (fun j _ => ?_)
          refine Measurable.const_mul ?_ _
          exact ((measurable_snd.comp measurable_snd).sub ((((cum_meas s j).comp measurable_fst).sub
            (measurable_fst.comp measurable_snd)).max measurable_const)).max measurable_const
        have backAt_meas : ∀ s : ℤ, 1 ≤ s →
            Measurable (fun p : (ℤ → ℝ) × ℝ × ℝ => backlogAt I p.1 s p.2.1 p.2.2) := by
          intro s h1
          simp only [backAt_eq _ s _ _ h1]
          refine Measurable.const_mul ?_ _
          exact (((cum_meas s _).comp measurable_fst).sub ((measurable_fst.comp measurable_snd).add
            (measurable_snd.comp measurable_snd))).max measurable_const
        obtain ⟨hB, hhB⟩ : ∃ hB : ℤ → Ω → ℝ, ∀ s ω, hB s ω =
          marginalHolding I (fun j => M.process.D j ω) (fun j => randomizedPolicy M r j ω) s := ⟨_, fun _ _ => rfl⟩
        obtain ⟨pB, hpB⟩ : ∃ pB : ℤ → Ω → ℝ, ∀ s ω, pB s ω =
          marginalBacklog I (fun j => M.process.D j ω) (fun j => randomizedPolicy M r j ω) s := ⟨_, fun _ _ => rfl⟩
        have bal : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) - I.L → ∀ A : Set Ω, MeasurableSet[M.pre s] A →
            ∫⁻ ω in A, ENNReal.ofReal (hB s ω) ∂M.μ = ∫⁻ ω in A, ENNReal.ofReal (pB s ω) ∂M.μ := by
          intro s h1 h2 A hA
          simp only [hhB, hpB, hold_B s _ h1, back_B s _ h1 h2]
          rw [condcost (fun d x q => holdingAt I d s x q) (holdAt_meas s h1) s h1 h2 A hA,
            condcost (fun d x q => backlogAt I d s x q) (backAt_meas s h1) s h1 h2 A hA]
          refine lintegral_congr ?_
          intro ω
          exact hr s h1 h2 ω
        have pol_meas : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) → Measurable (randomizedPolicy M r s) :=
          fun s h1 h2 => (feas.adapted s h1 h2).mono (M.post.le s) le_rfl
        have hB_meas : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) - I.L → Measurable (hB s) := by
          intro s h1 h2
          have e : hB s = fun ω => holdingAt I (path ω) s (roundingState M r (s-1).toNat ω)
              (randomizedPolicy M r s ω) := funext fun ω => (hhB s ω).trans (hold_B s ω h1)
          have hst : Measurable (roundingState M r (s-1).toNat) :=
            (st_meas s h1 (by omega)).mono (M.pre.le s) le_rfl
          have hpo : Measurable (randomizedPolicy M r s) := pol_meas s h1 (by omega)
          have hpr : Measurable (fun ω => (path ω, roundingState M r (s-1).toNat ω, randomizedPolicy M r s ω)) :=
            path_meas.prodMk (hst.prodMk hpo)
          have hco := (holdAt_meas s h1).comp hpr
          rw [e]
          exact hco
        have pB_meas : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) - I.L → Measurable (pB s) := by
          intro s h1 h2
          have e : pB s = fun ω => backlogAt I (path ω) s (roundingState M r (s-1).toNat ω)
              (randomizedPolicy M r s ω) := funext fun ω => (hpB s ω).trans (back_B s ω h1 h2)
          have hst : Measurable (roundingState M r (s-1).toNat) :=
            (st_meas s h1 (by omega)).mono (M.pre.le s) le_rfl
          have hpo : Measurable (randomizedPolicy M r s) := pol_meas s h1 (by omega)
          have hpr : Measurable (fun ω => (path ω, roundingState M r (s-1).toNat ω, randomizedPolicy M r s ω)) :=
            path_meas.prodMk (hst.prodMk hpo)
          have hco := (backAt_meas s h1).comp hpr
          rw [e]
          exact hco
        have hB_nn : ∀ s : ℤ, 1 ≤ s → ∀ ω, 0 ≤ hB s ω := by
          intro s h1 ω; rw [hhB]; exact hold_nonneg _ _ s h1
        have pB_nn : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) - I.L → ∀ ω, 0 ≤ pB s ω := by
          intro s h1 h2 ω; rw [hpB]; exact back_nonneg _ _ s h1 h2
        -- integrality
        have Xt_int : ∀ Q : ℤ → ℝ, (∀ t : ℤ, 1 ≤ t → t ≤ (I.T : ℤ) → ∃ n : ℕ, Q t = n) →
            ∀ n : ℕ, (n : ℤ) ≤ I.T → ∃ k : ℤ, Xt Q ((n:ℤ) + 1) = startingPosition I + k := by
          intro Q hQ n
          induction n with
          | zero => intro _; exact ⟨0, by simp [Xt_one]⟩
          | succ n ih =>
            intro hn
            push_cast at hn ⊢
            obtain ⟨k, hk⟩ := ih (by omega)
            obtain ⟨m, hm⟩ := hQ ((n:ℤ)+1) (by omega) (by omega)
            refine ⟨k + m, ?_⟩
            rw [Xt_succ _ _ (by omega), hk, hm]; push_cast; ring
        have Xt_int' : ∀ Q : ℤ → ℝ, (∀ t : ℤ, 1 ≤ t → t ≤ (I.T : ℤ) → ∃ n : ℕ, Q t = n) →
            ∀ t : ℤ, 1 ≤ t → t ≤ I.T + 1 → ∃ k : ℤ, Xt Q t = startingPosition I + k := by
          intro Q hQ t h1 h2
          obtain ⟨k, hk⟩ := Xt_int Q hQ (t-1).toNat (by omega)
          refine ⟨k, ?_⟩
          rw [← hk]; congr 1; omega
        obtain ⟨A, hA⟩ : ∃ A : ℤ → Set Ω, ∀ s, A s = {ω | roundingState M r (s-1).toNat ω +
            cumDemand (fun j => M.process.D j ω) 1 (s-1) +
            ((⌊r.root s ω (roundingState M r (s-1).toNat ω)⌋ : ℤ) : ℝ) + 1 ≤
            Xt (fun j => P j ω) (s+1)} := ⟨_, fun _ => rfl⟩
        have A_meas : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) - I.L → MeasurableSet[M.pre s] (A s) := by
          intro s h1 h2
          rw [hA]
          have hx := st_meas s h1 (by omega)
          have hq := order_meas s _ hx
          have hfl : Measurable[M.pre s] (fun ω => ((⌊r.root s ω (roundingState M r (s-1).toNat ω)⌋ : ℤ) : ℝ)) :=
            ((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp Int.measurable_floor).comp hq
          have hc : Measurable[M.pre s] (fun ω => cumDemand (fun j => M.process.D j ω) 1 (s-1)) := by
            unfold cumDemand
            refine Finset.measurable_sum _ (fun i hi => ?_)
            simp only [Finset.mem_Icc] at hi
            exact (M.process.measurable i (by omega) (by omega)).mono (M.pre.mono (by omega)) le_rfl
          have hXP : Measurable[M.pre s] (fun ω => Xt (fun j => P j ω) (s+1)) := by
            simp only [hXt]
            refine Measurable.const_add ?_ _
            refine Finset.measurable_sum _ (fun i hi => ?_)
            simp only [Finset.mem_Ico] at hi
            unfold order
            by_cases h : i ≤ 0
            · simp only [h, if_true]; exact measurable_const
            · simp only [h, if_false]
              exact (hP.adapted i (by omega) (by omega)).mono (M.pre.mono (by omega)) le_rfl
          exact measurableSet_le (((hx.add hc).add hfl).add_const 1) hXP
        have XB_eq : ∀ (s : ℤ) (ω : Ω), 1 ≤ s → Xt (fun j => randomizedPolicy M r j ω) s =
            roundingState M r (s-1).toNat ω + cumDemand (fun j => M.process.D j ω) 1 (s-1) := by
          intro s ω h1
          rw [st_eq s ω h1, inv_eq]; ring
        have A_mem : ∀ (s : ℤ) (ω : Ω), 1 ≤ s → s ≤ (I.T : ℤ) - I.L → ω ∈ A s →
            Xt (fun j => randomizedPolicy M r j ω) (s+1) ≤ Xt (fun j => P j ω) (s+1) := by
          intro s ω h1 h2 h
          rw [hA] at h
          simp only [Set.mem_setOf_eq] at h
          rw [Xt_succ _ s h1, XB_eq s ω h1, pol_in s ω h1 h2]
          have := rounded_hi (r.root s ω (roundingState M r (s - 1).toNat ω)) (M.coin s ω)
          linarith
        have A_notMem : ∀ (s : ℤ) (ω : Ω), 1 ≤ s → s ≤ (I.T : ℤ) - I.L → ω ∉ A s →
            Xt (fun j => P j ω) (s+1) ≤ Xt (fun j => randomizedPolicy M r j ω) (s+1) := by
          intro s ω h1 h2 h
          rw [hA] at h
          simp only [Set.mem_setOf_eq, not_le] at h
          rw [Xt_succ (fun j => randomizedPolicy M r j ω) s h1, pol_in s ω h1 h2]
          rw [← XB_eq s ω h1] at h
          have hlo := rounded_lo (r.root s ω (roundingState M r (s - 1).toNat ω)) (M.coin s ω)
          obtain ⟨k, hk⟩ := Xt_int' (fun j => randomizedPolicy M r j ω) (fun t _ _ => pol_nat t ω) s h1 (by omega)
          obtain ⟨k', hk'⟩ := Xt_int' (fun j => P j ω) (fun t a b => hP_integer t a b ω) (s+1) (by omega) (by omega)
          refine le_trans ?_ (add_le_add le_rfl hlo)
          rw [hk, hk'] at h ⊢
          have h' : (k' : ℝ) < ((k + ⌊r.root s ω (roundingState M r (s - 1).toNat ω)⌋ + 1 : ℤ) : ℝ) := by
            push_cast; linarith
          have h'' := Int.lt_add_one_iff.mp (Int.cast_lt.mp h')
          have h3 : (k' : ℝ) ≤ ((k + ⌊r.root s ω (roundingState M r (s - 1).toNat ω)⌋ : ℤ) : ℝ) :=
            Int.cast_le.mpr h''
          push_cast at h3
          linarith
        -- final assembly
        classical
        obtain ⟨w, hw⟩ : ∃ w : ℤ → Ω → ℝ, ∀ s ω, w s ω = if ω ∈ A s then hB s ω else pB s ω := ⟨_, fun _ _ => rfl⟩
        have w_meas : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) - I.L → Measurable (w s) := by
          intro s h1 h2
          have : w s = fun ω => if ω ∈ A s then hB s ω else pB s ω := funext (hw s)
          rw [this]
          exact Measurable.ite (M.pre.le s _ (A_meas s h1 h2)) (hB_meas s h1 h2) (pB_meas s h1 h2)
        have w_nn : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) - I.L → ∀ ω, 0 ≤ w s ω := by
          intro s h1 h2 ω
          rw [hw]; split_ifs
          · exact hB_nn s h1 ω
          · exact pB_nn s h1 h2 ω
        have step : ∀ s : ℤ, 1 ≤ s → s ≤ (I.T : ℤ) - I.L →
            ∫⁻ ω, ENNReal.ofReal (hB s ω + pB s ω) ∂M.μ = 2 * ∫⁻ ω, ENNReal.ofReal (w s ω) ∂M.μ := by
          intro s h1 h2
          have hAm := M.pre.le s _ (A_meas s h1 h2)
          have e1 : ∀ ω, ENNReal.ofReal (hB s ω + pB s ω) = ENNReal.ofReal (hB s ω) + ENNReal.ofReal (pB s ω) :=
            fun ω => ENNReal.ofReal_add (hB_nn s h1 ω) (pB_nn s h1 h2 ω)
          simp only [e1]
          rw [lintegral_add_left (hB_meas s h1 h2).ennreal_ofReal,
            ← lintegral_add_compl (fun ω => ENNReal.ofReal (hB s ω)) hAm,
            ← lintegral_add_compl (fun ω => ENNReal.ofReal (pB s ω)) hAm,
            ← lintegral_add_compl (fun ω => ENNReal.ofReal (w s ω)) hAm]
          have f1 : ∫⁻ ω in A s, ENNReal.ofReal (w s ω) ∂M.μ = ∫⁻ ω in A s, ENNReal.ofReal (hB s ω) ∂M.μ := by
            refine setLIntegral_congr_fun hAm ?_
            intro ω h
            simp only [hw]; rw [if_pos h]
          have f2 : ∫⁻ ω in (A s)ᶜ, ENNReal.ofReal (w s ω) ∂M.μ = ∫⁻ ω in (A s)ᶜ, ENNReal.ofReal (pB s ω) ∂M.μ := by
            refine setLIntegral_congr_fun hAm.compl ?_
            intro ω h
            simp only [hw]; rw [if_neg h]
          rw [f1, f2, ← bal s h1 h2 _ (A_meas s h1 h2),
            bal s h1 h2 _ (MeasurableSet.compl (A_meas s h1 h2)), two_mul]
        have red : expectedCost I M.μ M.process.D (randomizedPolicy M r) ≤
            2 * expectedCost I M.μ M.process.D P := by
          unfold expectedCost
          have e1 : ∀ ω, ENNReal.ofReal (marginalCost I (fun j => M.process.D j ω)
              (fun j => randomizedPolicy M r j ω)) =
              ∑ s ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L), ENNReal.ofReal (hB s ω + pB s ω) := by
            intro ω
            unfold marginalCost
            rw [ENNReal.ofReal_sum_of_nonneg]
            · refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [hhB, hpB]
            · intro s hs
              simp only [Finset.mem_Icc] at hs
              exact add_nonneg (hold_nonneg _ _ s hs.1) (back_nonneg _ _ s hs.1 hs.2)
          simp only [e1]
          rw [lintegral_finsetSum' _ (fun s hs => by
            simp only [Finset.mem_Icc] at hs
            exact ((hB_meas s hs.1 hs.2).add (pB_meas s hs.1 hs.2)).ennreal_ofReal.aemeasurable)]
          rw [Finset.sum_congr rfl (fun s hs => step s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2),
            ← Finset.mul_sum]
          refine mul_le_mul_right ?_ 2
          rw [← lintegral_finsetSum' _ (fun s hs => by
            simp only [Finset.mem_Icc] at hs
            exact (w_meas s hs.1 hs.2).ennreal_ofReal.aemeasurable)]
          refine lintegral_mono ?_
          intro ω
          simp only
          rw [← ENNReal.ofReal_sum_of_nonneg (fun s hs => w_nn s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2 ω)]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold marginalCost
          rw [Finset.sum_add_distrib]
          have e2 : ∑ s ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L), w s ω =
              ∑ s ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L), (if ω ∈ A s then
                marginalHolding I (fun j => M.process.D j ω) (fun j => randomizedPolicy M r j ω) s else 0) +
              ∑ s ∈ Finset.Icc (1:ℤ) ((I.T:ℤ) - I.L), (if ω ∈ A s then 0 else
                marginalBacklog I (fun j => M.process.D j ω) (fun j => randomizedPolicy M r j ω) s) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [hw, hhB, hpB]
            split_ifs <;> simp
          rw [e2]
          refine add_le_add ?_ ?_
          · exact lem42 _ _ _ (fun s => ω ∈ A s) (fun t _ _ => pol_nonneg t ω) (fun t a b => hP.nonneg t a b ω)
              (fun t a b h => A_mem t ω a b h)
          · refine Finset.sum_le_sum (fun s hs => ?_)
            simp only [Finset.mem_Icc] at hs
            split_ifs with h
            · exact back_nonneg _ _ s hs.1 hs.2
            · exact lem43 _ _ _ s hs.1 hs.2 (A_notMem s ω hs.1 hs.2 h)
        have cumD_meas : ∀ j : ℤ, j ≤ (I.T:ℤ) → Measurable (fun ω => cumDemand (fun j => M.process.D j ω) 1 j) := by
          intro j hj
          have : (fun ω => cumDemand (fun j => M.process.D j ω) 1 j) = fun ω => cumDemand (path ω) 1 j :=
            funext fun ω => (path_cum ω 1 j hj).symm
          rw [this]; exact (cum_meas 1 j).comp path_meas
        have K_meas : Measurable (fun ω => K (fun j => M.process.D j ω)) := by
          simp only [hK]
          refine Measurable.add ?_ ?_
          · refine Finset.measurable_sum _ (fun j hj => ?_)
            simp only [Finset.mem_Icc, Finset.mem_filter] at hj
            unfold periodCost
            simp only [net_eq]
            have hm := cumD_meas j hj.1.2
            exact (((hm.const_sub _).max measurable_const).const_mul _).add
              (((hm.const_sub _).neg.max measurable_const).const_mul _)
          · refine Finset.measurable_sum _ (fun j hj => ?_)
            simp only [Finset.mem_Icc] at hj
            exact (((cumD_meas j hj.2).const_sub _).max measurable_const).const_mul _
        have mc_nn : ∀ d Q : ℤ → ℝ, 0 ≤ marginalCost I d Q := by
          intro d Q
          refine Finset.sum_nonneg (fun s hs => ?_)
          simp only [Finset.mem_Icc] at hs
          exact add_nonneg (hold_nonneg _ _ s hs.1) (back_nonneg _ _ s hs.1 hs.2)
        have full_int : ∀ Q : ℤ → Ω → ℝ, (∀ t : ℤ, 1 ≤ t → t ≤ (I.T : ℤ) → ∀ ω, 0 ≤ Q t ω) →
            expectedFullCost I M.μ M.process.D Q =
              ∫⁻ ω, ENNReal.ofReal (K (fun j => M.process.D j ω)) ∂M.μ + expectedCost I M.μ M.process.D Q := by
          intro Q hQ
          unfold expectedFullCost expectedCost
          rw [← lintegral_add_left K_meas.ennreal_ofReal]
          refine lintegral_congr (fun ω => ?_)
          rw [full_eq _ (fun j => Q j ω) (fun t a b => hQ t a b ω), ENNReal.ofReal_add (K_nonneg _) (mc_nn _ _)]
        refine ⟨feas, fun s _ _ ω => pol_nat s ω, red, ?_⟩
        rw [full_int _ (fun t _ _ ω => pol_nonneg t ω), full_int P hP.nonneg, mul_add]
        refine add_le_add ?_ red
        rw [two_mul]
        exact le_self_add
