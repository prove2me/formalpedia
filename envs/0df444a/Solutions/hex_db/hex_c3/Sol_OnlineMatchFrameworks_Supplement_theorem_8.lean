-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:36:59.144422+00:00
-- url     : https://prove2.me/submissions/0045c0fb-686c-42a1-9325-dc81010730cb

import Definitions.hex_bd.hex_14.Def_OnlineMatchFrameworks_Supplement_StandardLP
import Definitions.hex_3f.hex_d2.Def_OnlineMatchFrameworks_Offline
import Definitions.hex_16.hex_cf.Def_OnlineMatchFrameworks_PatienceModels

open OnlineMatchFrameworks
open OnlineMatchFrameworks.Supplement

/-- **Theorem 8.** arXiv:1907.03963v6, Theorem 8, p.31: "The LP given by the objective function (1) and
constraints (1a)–(1c) has a stochasticity gap of at most ≈0.544."

**Formalization Note.** The constant behind "≈0.544" is `2 - 2γ - γ²` with `γ = e^{-γ}` (proof, p.54).
A gap of at most that constant means: for every `ε > 0` some instance with known patience values `θ v`
has a positive LP value and `OPT(G) ≤ (2 - 2γ - γ² + ε) · LP(G)`, with the published offline `OPT`. The
budget of (1c) is then `tailBudget (deterministicTail θ) v = θ v`. Patience is known, as §6.1 says ("a
standard LP relaxation for bipartite matching with (known) patience constraints", p.30); with a random
patience the budget `E[θ_v]` alone would push the ratio to `0`, for reasons unrelated to the random
graphs of the proof. -/
theorem solution :
    ∃ γ : ℝ, γ = Real.exp (-γ) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (a b : ℕ) (G : OnlineMatchFrameworks.Instance (Fin a) (Fin b)) (θ : Fin b → ℕ),
          (∀ v l, G.surv v l =
            OnlineMatchFrameworks.tailSurvival (OnlineMatchFrameworks.deterministicTail θ) v l) ∧
          0 < standardLPValue G
            (OnlineMatchFrameworks.tailBudget (OnlineMatchFrameworks.deterministicTail θ)) ∧
          G.OPT ≤ (2 - 2 * γ - γ ^ 2 + ε) * standardLPValue G
            (OnlineMatchFrameworks.tailBudget (OnlineMatchFrameworks.deterministicTail θ)) := by
              obtain ⟨γ, hγ0, hγ1, hγeq⟩ : ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 0.568 ∧ γ = Real.exp (-γ) := by
                have hcont : ContinuousOn (fun x : ℝ => x - Real.exp (-x)) (Set.Icc 0 0.568) := by fun_prop
                have h0 : (fun x : ℝ => x - Real.exp (-x)) 0 ≤ 0 := by simp
                have h1 : 0 ≤ (fun x : ℝ => x - Real.exp (-x)) 0.568 := by
                  simp only
                  have := Real.sum_le_exp_of_nonneg (x := 0.568) (by norm_num) 5
                  simp [Finset.sum_range_succ, Nat.factorial] at this
                  rw [Real.exp_neg, sub_nonneg]
                  have hp := Real.exp_pos 0.568
                  rw [inv_le_iff_one_le_mul₀ hp]
                  nlinarith
                obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by norm_num) hcont ⟨h0, h1⟩
                exact ⟨c, hc.1, hc.2, by simp only at hfc; linarith⟩
              let θ : Fin 8 → ℕ := fun _ => 8
              let I : OnlineMatchFrameworks.Instance (Fin 8) (Fin 8) :=
                { p := fun _ _ => 1/8
                  w := fun _ => 1
                  surv := OnlineMatchFrameworks.tailSurvival (OnlineMatchFrameworks.deterministicTail θ)
                  p_nonneg := by intros; norm_num
                  p_le_one := by intros; norm_num
                  w_nonneg := by intros; norm_num
                  surv_nonneg := by
                    intro v l
                    simp only [OnlineMatchFrameworks.tailSurvival, OnlineMatchFrameworks.deterministicTail]
                    split_ifs <;> norm_num
                  surv_le_one := by
                    intro v l
                    simp only [OnlineMatchFrameworks.tailSurvival, OnlineMatchFrameworks.deterministicTail]
                    split_ifs <;> norm_num
                  surv_mono := by
                    intro v l l' h
                    have := h.length_le
                    simp only [OnlineMatchFrameworks.tailSurvival, OnlineMatchFrameworks.deterministicTail, θ]
                    rcases Nat.lt_or_ge (l.length + 1) 9 with h1 | h1
                    · rw [if_pos (by omega), if_pos (by omega)]
                    · rw [if_neg (by omega)]; split_ifs <;> norm_num }
              have hLP : (8:ℝ) ≤ standardLPValue I
                  (OnlineMatchFrameworks.tailBudget (OnlineMatchFrameworks.deterministicTail θ)) := by
                unfold standardLPValue
                have hfeas : IsStandardFeasible I
                    (OnlineMatchFrameworks.tailBudget (OnlineMatchFrameworks.deterministicTail θ))
                    (fun _ _ => 1) := {
                  item_le_one := by intro u; simp [I]
                  customer_le_one := by intro u; simp [I]
                  probes_le_budget := by
                    intro v
                    calc ENNReal.ofReal (∑ u : Fin 8, (1:ℝ))
                        = ∑ k ∈ Finset.range 8, ENNReal.ofReal
                            (OnlineMatchFrameworks.deterministicTail θ v (k+1)) := by
                          simp [OnlineMatchFrameworks.deterministicTail, θ, Finset.sum_range_succ]
                          norm_num
                      _ ≤ _ := ENNReal.sum_le_tsum _
                  nonneg := by intros; norm_num
                  le_one := by intros; norm_num }
                apply le_csSup
                · refine ⟨8, ?_⟩
                  rintro _ ⟨x, hx, rfl⟩
                  simp only [OnlineMatchFrameworks.Instance.objective]
                  calc ∑ u, ∑ v, x u v * I.p u v * I.w u ≤ ∑ u : Fin 8, ∑ v : Fin 8, (1:ℝ) * (1/8) * 1 := by
                        apply Finset.sum_le_sum; intro u _; apply Finset.sum_le_sum; intro v _
                        have := hx.le_one u v
                        simp only [I]; linarith
                    _ = 8 := by simp
                · exact ⟨fun _ _ => 1, hfeas, by simp [OnlineMatchFrameworks.Instance.objective, I]⟩
              have hOPT : I.OPT ≤ 4307/1000 := by
                let tbl : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 125, 235, 331, 414, 488, 552, 608, 657], [0, 235, 444, 630, 794, 940, 1068, 1182, 1282], [0, 331, 630, 899, 1140, 1356, 1549, 1721, 1873], [0, 415, 795, 1141, 1455, 1738, 1994, 2224, 2430], [0, 489, 941, 1357, 1739, 2088, 2405, 2692, 2952], [0, 553, 1070, 1550, 1995, 2406, 2782, 3126, 3438], [0, 609, 1184, 1722, 2225, 2693, 3126, 3525, 3890], [0, 658, 1284, 1875, 2431, 2953, 3439, 3890, 4307]]
                let Gn : ℕ → ℕ → ℕ := fun a r => (tbl.getD r []).getD a 0
                have htab : ∀ a < 9, ∀ r < 9, 1 ≤ r → Gn a (r-1) ≤ Gn a r ∧
                    8^a*(1000 + Gn (a-1) (r-1)) + 7^a * Gn a (r-1) ≤
                      8^a * Gn a r + 7^a * (1000 + Gn (a-1) (r-1)) := by
                  decide
                have h88 : Gn 8 8 = 4307 := by decide
                have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (7/8:ℝ)^i * (1/8) = 1 - (7/8)^n := by
                  intro n
                  induction n with
                  | zero => simp
                  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
                have hlin : ∀ S s X Y Z : ℝ, 0 ≤ S → S ≤ s → Y ≤ Z → s*X + (1-s)*Y ≤ Z →
                    S*X + (1-S)*Y ≤ Z := by
                  intro S s X Y Z h1 h2 h3 h4
                  rcases le_total X Y with hXY | hXY
                  · nlinarith
                  · nlinarith
                have key : ∀ T : OnlineMatchFrameworks.Strategy (Fin 8) (Fin 8), ∀ A R, T.ValidFrom A R →
                    I.value T ≤ (Gn A.card R.card : ℝ)/1000 := by
                  intro T
                  induction T with
                  | done => intro A R _; simp only [OnlineMatchFrameworks.Instance.value]; positivity
                  | visit v l g h ihg ihh =>
                    intro A R hv
                    obtain ⟨hvR, hnd, hlA, hg, hh⟩ := hv
                    simp only [OnlineMatchFrameworks.Instance.value]
                    have ha : A.card < 9 := by
                      have := Finset.card_le_univ A; simp at this; omega
                    have hr : R.card < 9 := by
                      have := Finset.card_le_univ R; simp at this; omega
                    have hr1 : 1 ≤ R.card := Finset.card_pos.mpr ⟨v, hvR⟩
                    have hlen : l.length ≤ A.card := by
                      rw [← List.toFinset_card_of_nodup hnd]
                      exact Finset.card_le_card (fun u hu => hlA u (List.mem_toFinset.mp hu))
                    have hmp : ∀ i : Fin l.length, 0 ≤ I.matchProb v l i ∧
                        I.matchProb v l i ≤ (7/8:ℝ)^(i:ℕ) * (1/8) := by
                      intro i
                      have hs0 := I.surv_nonneg v (l.take i)
                      have hs1 := I.surv_le_one v (l.take i)
                      have hprod : ((l.take i).map fun u => 1 - I.p u v).prod = (7/8:ℝ)^(i:ℕ) := by
                        simp only [I]
                        rw [List.map_const', List.prod_replicate, List.length_take]
                        norm_num
                      simp only [OnlineMatchFrameworks.Instance.matchProb, OnlineMatchFrameworks.Instance.reach]
                      rw [hprod]
                      have hp : I.p (l.get i) v = 1/8 := rfl
                      rw [hp]
                      have : (0:ℝ) ≤ (7/8)^(i:ℕ) := by positivity
                      constructor
                      · positivity
                      · nlinarith
                    have hS : ∑ i, I.matchProb v l i ≤ 1 - (7/8:ℝ)^A.card := by
                      calc ∑ i, I.matchProb v l i ≤ ∑ i : Fin l.length, (7/8:ℝ)^(i:ℕ) * (1/8) :=
                            Finset.sum_le_sum (fun i _ => (hmp i).2)
                        _ = 1 - (7/8:ℝ)^l.length := by
                            rw [Fin.sum_univ_eq_sum_range (fun i => (7/8:ℝ)^i * (1/8)), hgeom]
                        _ ≤ 1 - (7/8:ℝ)^A.card := by
                            have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num) hlen
                            linarith
                    have hS0 : 0 ≤ ∑ i, I.matchProb v l i := Finset.sum_nonneg (fun i _ => (hmp i).1)
                    have hX : ∀ i : Fin l.length, I.value (g (l.get i)) ≤ (Gn (A.card-1) (R.card-1) : ℝ)/1000 := by
                      intro i
                      have := ihg (l.get i) (A.erase (l.get i)) (R.erase v) (hg _ (List.get_mem _ _))
                      rwa [Finset.card_erase_of_mem (hlA _ (List.get_mem _ _)),
                        Finset.card_erase_of_mem hvR] at this
                    have hY : I.value h ≤ (Gn A.card (R.card-1) : ℝ)/1000 := by
                      have := ihh A (R.erase v) hh
                      rwa [Finset.card_erase_of_mem hvR] at this
                    have hw : ∀ u, I.w u = 1 := fun _ => rfl
                    have step1 : ∑ i : Fin l.length, I.matchProb v l i * (I.w (l.get i) + I.value (g (l.get i)))
                        ≤ (∑ i, I.matchProb v l i) * (1 + (Gn (A.card-1) (R.card-1) : ℝ)/1000) := by
                      rw [Finset.sum_mul]
                      apply Finset.sum_le_sum
                      intro i _
                      rw [hw]
                      exact mul_le_mul_of_nonneg_left (by linarith [hX i]) (hmp i).1
                    have step2 : (1 - ∑ i, I.matchProb v l i) * I.value h ≤
                        (1 - ∑ i, I.matchProb v l i) * ((Gn A.card (R.card-1) : ℝ)/1000) :=
                      mul_le_mul_of_nonneg_left hY (by
                        have : (0:ℝ) ≤ (7/8)^A.card := by positivity
                        linarith)
                    obtain ⟨t1, t2⟩ := htab A.card ha R.card hr hr1
                    have t1' : ((Gn A.card (R.card-1) : ℕ) : ℝ) ≤ Gn A.card R.card := by exact_mod_cast t1
                    have t2' : (8:ℝ)^A.card * (1000 + Gn (A.card-1) (R.card-1)) + 7^A.card * Gn A.card (R.card-1)
                        ≤ 8^A.card * Gn A.card R.card + 7^A.card * (1000 + Gn (A.card-1) (R.card-1)) := by
                      exact_mod_cast t2
                    have hcond : (1 - (7/8:ℝ)^A.card) * (1 + (Gn (A.card-1) (R.card-1) : ℝ)/1000) +
                        (1 - (1 - (7/8:ℝ)^A.card)) * ((Gn A.card (R.card-1) : ℝ)/1000) ≤
                        (Gn A.card R.card : ℝ)/1000 := by
                      have h8 : (0:ℝ) < 8^A.card := by positivity
                      rw [div_pow]
                      rw [← mul_le_mul_iff_of_pos_left (mul_pos h8 (by norm_num : (0:ℝ) < 1000))]
                      have e : ∀ z : ℝ, (8:ℝ)^A.card * 1000 * z = z * 8^A.card * 1000 := fun z => by ring
                      field_simp
                      linarith
                    have := hlin _ _ _ _ _ hS0 hS (by linarith) hcond
                    linarith
                unfold OnlineMatchFrameworks.Instance.OPT
                have : Nonempty {T : OnlineMatchFrameworks.Strategy (Fin 8) (Fin 8) //
                    T.ValidFrom Finset.univ Finset.univ} := ⟨⟨.done, trivial⟩⟩
                apply ciSup_le
                intro T
                have := key T.1 _ _ T.2
                simp only [Finset.card_univ, Fintype.card_fin] at this
                rw [h88] at this
                exact_mod_cast this
              refine ⟨γ, hγeq, fun ε hε => ⟨8, 8, I, θ, fun _ _ => rfl, by linarith, ?_⟩⟩
              have hc : (0.5413:ℝ) ≤ 2 - 2 * γ - γ ^ 2 := by nlinarith
              calc I.OPT ≤ 4307/1000 := hOPT
                _ ≤ (2 - 2 * γ - γ ^ 2 + ε) * 8 := by nlinarith
                _ ≤ _ := mul_le_mul_of_nonneg_left hLP (by linarith)
