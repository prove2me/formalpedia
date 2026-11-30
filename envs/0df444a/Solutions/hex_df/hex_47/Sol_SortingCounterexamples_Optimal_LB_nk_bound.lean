-- Prove2me | solution 1 for SortingCounterexamples.Optimal.LB.nk_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:49:36.231313+00:00
-- url     : https://prove2.me/submissions/38df3489-716f-43d8-8779-0173208d7376

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol
import Theorems.hex_c0.hex_b3.Thm_SortingCounterexamples_Optimal_LB_queries_measurable

open MeasureTheory
open scoped ENNReal

open SortingCounterexamples.Optimal

namespace F6NK

theorem le_queries_iff {n : ℕ} (L : DetLearner n) (O : Oracle n) (m : ℕ) :
    (m : ℕ∞) ≤ queries L O ↔ ∀ t < m, run L O t ≠ none := by
  unfold queries
  simp only [le_iInf_iff]
  constructor
  · intro h t ht hrun
    have := h t hrun
    have : m ≤ t := by exact_mod_cast this
    omega
  · intro h t hrun
    by_contra hc
    have hc' : t < m := by
      have : (t : ℕ∞) < m := lt_of_not_ge hc
      exact_mod_cast this
    exact h t hc' hrun

open Classical in
theorem lieCount_append {n : ℕ} (σ : Ranking n) (h : Transcript n) (π : Ranking n) (s : ItemPair n) :
    lieCount σ (h ++ [(π, s)]) = lieCount σ h + (if Truthful π σ s then 0 else 1) := by
  classical
  unfold lieCount
  rw [List.countP_append]
  congr 1
  by_cases hT : Truthful π σ s <;> simp [hT]

variable {m : ℕ}

theorem one_ne_zero' : (1 : Fin (m + 2)) ≠ 0 := by
  rw [Ne, Fin.one_eq_zero_iff]; omega

theorem ne_succ (r : Fin (m + 2)) : r ≠ r + 1 := by
  intro h
  have : (1 : Fin (m+2)) = 0 := by
    have := congrArg (· - r) h
    simpa using this.symm
  exact one_ne_zero' this

/-- the cycle edge `{r, r+1}` -/
def e (r : Fin (m + 2)) : ItemPair (m + 2) := ⟨{r, r + 1}, Finset.card_pair (ne_succ r)⟩

/-- the order obtained by breaking the cycle at edge `R`: `R+1, R+2, …, R`. -/
def sig (R : Fin (m + 2)) : Ranking (m + 2) := Equiv.addRight (R + 1)

theorem last_eq : Fin.last (m + 1) = -1 := by
  have := Fin.last_add_one (m + 1)
  exact eq_neg_of_add_eq_zero_left this

theorem sig_before_iff (R i j : Fin (m + 2)) :
    (sig R).Before i j ↔ i - (R + 1) < j - (R + 1) := by
  unfold Ranking.Before sig
  simp [Equiv.addRight, sub_eq_add_neg]

theorem sig_before_edge (R r : Fin (m + 2)) (hr : r ≠ R) : (sig R).Before r (r + 1) := by
  rw [sig_before_iff]
  have h1 : r + 1 - (R + 1) = (r - (R + 1)) + 1 := by abel
  rw [h1, Fin.lt_add_one_iff, lt_iff_le_and_ne]
  refine ⟨Fin.le_last _, ?_⟩
  rw [last_eq]
  intro h
  apply hr
  have : r = (R + 1) + -1 := by rw [← h]; abel
  rw [this]; abel

theorem sig_before_R (R : Fin (m + 2)) : (sig R).Before (R + 1) R := by
  rw [sig_before_iff]
  have h1 : R + 1 - (R + 1) = 0 := sub_self _
  have h2 : R - (R + 1) = Fin.last (m+1) := by rw [last_eq]; abel
  rw [h1, h2]
  exact Fin.pos_iff_ne_zero.mpr (by
    intro h; have := congrArg Fin.val h; simp at this)

theorem before_asymm {n : ℕ} (π : Ranking n) (i j : Fin n) : π.Before i j → ¬ π.Before j i := by
  unfold Ranking.Before; intro h1 h2; exact lt_asymm h1 h2

theorem before_irrefl {n : ℕ} (π : Ranking n) (i : Fin n) : ¬ π.Before i i := by
  unfold Ranking.Before; exact lt_irrefl _

theorem exists_viol (π : Ranking (m + 2)) : ∃ r, π.Before (r + 1) r := by
  refine ⟨π (Fin.last (m+1)), ?_⟩
  unfold Ranking.Before
  rw [Equiv.symm_apply_apply]
  refine lt_of_le_of_ne (Fin.le_last _) ?_
  intro h
  have : π (π.symm (π (Fin.last (m + 1)) + 1)) = π (Fin.last (m+1)) := by rw [h]
  rw [Equiv.apply_symm_apply] at this
  exact ne_succ _ this.symm

noncomputable def viol (π : Ranking (m + 2)) : Fin (m + 2) := Classical.choose (exists_viol π)

theorem viol_spec (π : Ranking (m + 2)) : π.Before (viol π + 1) (viol π) :=
  Classical.choose_spec (exists_viol π)

theorem truthful_edge_iff (π : Ranking (m + 2)) (R r : Fin (m + 2)) (hv : π.Before (r + 1) r) :
    Truthful π (sig R) (e r) ↔ r ≠ R := by
  constructor
  · rintro ⟨i, hi, j, hj, h1, h2⟩ hrR
    subst hrR
    simp only [e, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact before_irrefl _ _ h1
    · exact before_asymm _ _ _ hv h1
    · exact before_asymm _ _ _ (sig_before_R _) h2
    · exact before_irrefl _ _ h1
  · intro hr
    exact ⟨r + 1, by simp [e], r, by simp [e], hv, sig_before_edge R r hr⟩

theorem exists_truthful {n : ℕ} (π σ : Ranking n) (h : π ≠ σ) : ∃ s, Truthful π σ s := by
  by_contra hno
  apply h
  have key : ∀ i j, π.Before i j → σ.Before i j := by
    intro i j hij
    have hne : i ≠ j := by rintro rfl; exact before_irrefl _ _ hij
    by_contra hc
    apply hno
    refine ⟨⟨{i, j}, Finset.card_pair hne⟩, i, by simp, j, by simp, hij, ?_⟩
    unfold Ranking.Before at hc ⊢
    rcases lt_or_gt_of_ne (fun h' : σ.symm j = σ.symm i => hne (σ.symm.injective h'.symm)) with h1 | h1
    · exact h1
    · exact absurd h1 hc
  have hmono : StrictMono (σ.symm ∘ π) := by
    intro a b hab
    have := key (π a) (π b) (by unfold Ranking.Before; simpa using hab)
    exact this
  have := hmono.eq_id
  ext a
  have h2 := congrFun this a
  simp only [Function.comp_apply, id_eq] at h2
  have : π a = σ a := by have := congrArg σ h2; simpa using this
  rw [this]

noncomputable def tp (σ π : Ranking (m + 2)) : ItemPair (m + 2) := by
  classical
  exact if h : ∃ s, Truthful π σ s then Classical.choose h else e 0

theorem tp_spec (σ π : Ranking (m + 2)) (h : π ≠ σ) : Truthful π σ (tp σ π) := by
  classical
  have hex := exists_truthful π σ h
  unfold tp
  simp only [dif_pos hex]
  exact Classical.choose_spec hex

noncomputable def orc (k : ℕ) (R : Fin (m + 2)) : Oracle (m + 2) := by
  classical
  exact fun h π =>
    if viol π ≠ R then some (e (viol π))
    else if lieCount (sig R) h < k then some (e R)
    else if π = sig R then none
    else some (tp (sig R) π)

theorem run_succ_some {n : ℕ} (L : DetLearner n) (O : Oracle n) (t : ℕ) (h' : Transcript n)
    (hh : run L O (t + 1) = some h') :
    ∃ h s, run L O t = some h ∧ O h (L h) = some s ∧ h' = h ++ [(L h, s)] := by
  simp only [run] at hh
  cases hr : run L O t with
  | none => rw [hr] at hh; simp at hh
  | some h =>
    rw [hr] at hh
    simp only [Option.bind_some] at hh
    cases ho : O h (L h) with
    | none => rw [ho] at hh; simp at hh
    | some s => rw [ho] at hh; simp at hh; exact ⟨h, s, rfl, ho, hh.symm⟩

theorem adm (k : ℕ) (R : Fin (m + 2)) : Admissible (orc k R) (sig R) k := by
  classical
  intro L t
  induction t with
  | zero => intro h hh; simp [run] at hh; subst hh; simp [lieCount]
  | succ t ih =>
    intro h' hh
    obtain ⟨h, s, hr, hs, rfl⟩ := run_succ_some L _ t h' hh
    have hk := ih h hr
    rw [lieCount_append]
    unfold orc at hs
    split_ifs at hs with h1 h2 h3
    · cases hs
      rw [if_pos ((truthful_edge_iff _ R _ (viol_spec _)).2 h1)]; simpa using hk
    · cases hs
      split_ifs <;> omega
    · cases hs
      rw [if_pos (tp_spec _ _ h3)]; simpa using hk

/-- reference transcript: always answer the chosen violated edge -/
noncomputable def refT (L : DetLearner (m + 2)) : ℕ → Transcript (m + 2)
  | 0 => []
  | t + 1 => refT L t ++ [(L (refT L t), e (viol (L (refT L t))))]

noncomputable def cnt (L : DetLearner (m + 2)) (R : Fin (m + 2)) (t : ℕ) : ℕ :=
  lieCount (sig R) (refT L t)

theorem cnt_succ (L : DetLearner (m + 2)) (R : Fin (m + 2)) (t : ℕ) :
    cnt L R (t + 1) = cnt L R t + (if viol (L (refT L t)) = R then 1 else 0) := by
  unfold cnt
  rw [refT, lieCount_append]
  congr 1
  by_cases h : viol (L (refT L t)) = R
  · rw [if_pos h, if_neg]; rw [truthful_edge_iff _ R _ (viol_spec _)]; simpa using h
  · rw [if_neg h, if_pos]; exact (truthful_edge_iff _ R _ (viol_spec _)).2 h

theorem cnt_mono (L : DetLearner (m + 2)) (R : Fin (m + 2)) : Monotone (cnt L R) := by
  apply monotone_nat_of_le_succ
  intro t; rw [cnt_succ]; omega

theorem sum_cnt (L : DetLearner (m + 2)) (t : ℕ) : ∑ R, cnt L R t = t := by
  induction t with
  | zero => simp [cnt, refT, lieCount]
  | succ t ih =>
    simp only [cnt_succ, Finset.sum_add_distrib, ih]
    simp [Finset.sum_ite_eq]

theorem run_eq_ref (k : ℕ) (L : DetLearner (m + 2)) (R : Fin (m + 2)) (t : ℕ)
    (ht : cnt L R t ≤ k) : run L (orc k R) t = some (refT L t) := by
  classical
  induction t with
  | zero => simp [run, refT]
  | succ t ih =>
    have hle : cnt L R t ≤ k := le_trans (cnt_mono L R (Nat.le_succ t)) ht
    have ih' := ih hle
    simp only [run, ih', Option.bind_some]
    have : orc k R (refT L t) (L (refT L t)) = some (e (viol (L (refT L t)))) := by
      unfold orc
      by_cases h1 : viol (L (refT L t)) ≠ R
      · rw [if_pos h1]
      · rw [if_neg h1]
        have hR : viol (L (refT L t)) = R := by simpa using h1
        have hlt : lieCount (sig R) (refT L t) < k := by
          have := cnt_succ L R t
          rw [if_pos hR] at this
          unfold cnt at this ht
          omega
        rw [if_pos hlt, hR]
    rw [this]
    simp [refT]

noncomputable def Ncnt (k : ℕ) (L : DetLearner (m + 2)) (R : Fin (m + 2)) : ℕ :=
  ((Finset.range ((k + 1) * (m + 2))).filter (fun t => cnt L R t ≤ k)).card

theorem N_le_queries (k : ℕ) (L : DetLearner (m + 2)) (R : Fin (m + 2)) :
    ((Ncnt k L R : ℕ) : ℕ∞) ≤ queries L (orc k R) := by
  rw [le_queries_iff]
  intro t ht
  have hgood : cnt L R t ≤ k := by
    by_contra hc
    push Not at hc
    have : Ncnt k L R ≤ t := by
      unfold Ncnt
      calc _ ≤ (Finset.range t).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
            by_contra hxt
            push Not at hxt
            have := cnt_mono L R hxt
            omega
        _ = t := Finset.card_range t
    omega
  rw [run_eq_ref k L R t hgood]; simp

theorem nat_sum (k : ℕ) : ∀ n : ℕ,
    2 * ∑ t ∈ Finset.range ((k + 1) * n), (n - t / (k + 1)) = (k + 1) * n * (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (k + 1) * (n + 1) = (k + 1) * n + (k + 1) by ring, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range ((k + 1) * n), (n + 1 - x / (k + 1)) =
        ∑ x ∈ Finset.range ((k + 1) * n), (n - x / (k + 1)) + (k + 1) * n := by
      rw [show ∑ x ∈ Finset.range ((k + 1) * n), (n + 1 - x / (k + 1)) =
          ∑ x ∈ Finset.range ((k + 1) * n), ((n - x / (k + 1)) + 1) from
          Finset.sum_congr rfl (fun x hx => by
            simp only [Finset.mem_range] at hx
            have : x / (k + 1) < n := by
              rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
            omega)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have h2 : ∑ x ∈ Finset.range (k + 1), (n + 1 - ((k + 1) * n + x) / (k + 1)) = k + 1 := by
      rw [show ∑ x ∈ Finset.range (k + 1), (n + 1 - ((k + 1) * n + x) / (k + 1)) =
          ∑ x ∈ Finset.range (k + 1), 1 from Finset.sum_congr rfl (fun x hx => by
            simp only [Finset.mem_range] at hx
            have : ((k + 1) * n + x) / (k + 1) = n := by
              rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx]; simp
            omega)]
      simp
    rw [h1, h2]
    nlinarith [ih]

theorem good_count (k : ℕ) (L : DetLearner (m + 2)) (t : ℕ) :
    (m + 2) - t / (k + 1) ≤ (Finset.univ.filter (fun R => cnt L R t ≤ k)).card := by
  classical
  have hbad : (Finset.univ.filter (fun R => ¬ cnt L R t ≤ k)).card * (k + 1) ≤ t := by
    calc (Finset.univ.filter (fun R => ¬ cnt L R t ≤ k)).card * (k + 1)
        = ∑ R ∈ Finset.univ.filter (fun R => ¬ cnt L R t ≤ k), (k + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ R ∈ Finset.univ.filter (fun R => ¬ cnt L R t ≤ k), cnt L R t := by
          apply Finset.sum_le_sum; intro R hR; simp only [Finset.mem_filter] at hR; omega
      _ ≤ ∑ R, cnt L R t := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = t := sum_cnt L t
  have hb2 : (Finset.univ.filter (fun R => ¬ cnt L R t ≤ k)).card ≤ t / (k + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).2 hbad
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m+2))))
    (p := fun R => cnt L R t ≤ k)
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  omega

theorem sum_N (k : ℕ) (L : DetLearner (m + 2)) :
    (k + 1) * (m + 2) * (m + 3) ≤ 2 * ∑ R, Ncnt k L R := by
  classical
  have hswap : ∑ R, Ncnt k L R =
      ∑ t ∈ Finset.range ((k + 1) * (m + 2)), (Finset.univ.filter (fun R => cnt L R t ≤ k)).card := by
    unfold Ncnt
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have := nat_sum k (m + 2)
  have hle : ∑ t ∈ Finset.range ((k + 1) * (m + 2)), ((m + 2) - t / (k + 1)) ≤
      ∑ t ∈ Finset.range ((k + 1) * (m + 2)), (Finset.univ.filter (fun R => cnt L R t ≤ k)).card :=
    Finset.sum_le_sum fun t _ => good_count k L t
  have : (k + 1) * (m + 2) * (m + 2 + 1) = (k + 1) * (m + 2) * (m + 3) := by ring
  omega

end F6NK

open F6NK in
theorem solution : ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (L : Ω → DetLearner n), IsRandomizedLearner L →
      ∃ (σ : Ranking n) (O : Oracle n), Admissible O σ k ∧
        ((n + 1) * (k + 1) / 2 : ℝ≥0∞) ≤ ∫⁻ ω, ((queries (L ω) O : ℕ∞) : ℝ≥0∞) ∂μ := by
  intro n hn k Ω _ μ _ L hL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set B : ℝ≥0∞ := ((((m + 2 : ℕ) : ℝ≥0∞) + 1) * ((k : ℝ≥0∞) + 1) / 2) with hB
  -- pointwise bound
  have hpt : ∀ ω, ((m + 2 : ℕ) : ℝ≥0∞) * B ≤ ∑ R, ((queries (L ω) (orc k R) : ℕ∞) : ℝ≥0∞) := by
    intro ω
    have h1 : ∀ R, ((Ncnt k (L ω) R : ℕ) : ℝ≥0∞) ≤ ((queries (L ω) (orc k R) : ℕ∞) : ℝ≥0∞) := by
      intro R
      have := N_le_queries k (L ω) R
      calc ((Ncnt k (L ω) R : ℕ) : ℝ≥0∞) = (((Ncnt k (L ω) R : ℕ) : ℕ∞) : ℝ≥0∞) := by simp
        _ ≤ _ := by exact_mod_cast this
    refine le_trans ?_ (Finset.sum_le_sum fun R _ => h1 R)
    have hnat := sum_N k (L ω)
    have hc : (((k + 1) * (m + 2) * (m + 3) : ℕ) : ℝ≥0∞) ≤ 2 * ∑ R, ((Ncnt k (L ω) R : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    rw [hB, ← mul_div_assoc, ENNReal.div_le_iff (by norm_num) (by norm_num)]
    calc ((m + 2 : ℕ) : ℝ≥0∞) * ((((m + 2 : ℕ) : ℝ≥0∞) + 1) * ((k : ℝ≥0∞) + 1))
        = (((k + 1) * (m + 2) * (m + 3) : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ 2 * ∑ R, ((Ncnt k (L ω) R : ℕ) : ℝ≥0∞) := hc
      _ = _ := by ring
  have hmeas : ∀ R, Measurable (fun ω => ((queries (L ω) (orc k R) : ℕ∞) : ℝ≥0∞)) :=
    fun R => LB.queries_measurable L hL (orc k R)
  have hint : ((m + 2 : ℕ) : ℝ≥0∞) * B ≤ ∑ R, ∫⁻ ω, ((queries (L ω) (orc k R) : ℕ∞) : ℝ≥0∞) ∂μ := by
    rw [← lintegral_finset_sum _ (fun R _ => hmeas R)]
    calc ((m + 2 : ℕ) : ℝ≥0∞) * B = ∫⁻ _ω, ((m + 2 : ℕ) : ℝ≥0∞) * B ∂μ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono hpt
  by_contra hcon
  push Not at hcon
  have hlt : ∑ R, ∫⁻ ω, ((queries (L ω) (orc k R) : ℕ∞) : ℝ≥0∞) ∂μ < ∑ _R : Fin (m + 2), B := by
    apply ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro R _
    have := hcon (sig R) (orc k R) (adm k R)
    simpa [hB] using this
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  exact absurd hint (not_le.2 hlt)
