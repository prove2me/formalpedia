-- Prove2me | solution 1 for BeyondLowerQuota.observation_24_adams_av_simple_thiele
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:38:03.8607+00:00
-- url     : https://prove2.me/submissions/eb9e871e-960f-4182-866d-85564a257c9d

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
namespace BLQ_T17O
open BeyondLowerQuota
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
lemma ws_succ (w : ℕ → ℝ) (t : ℕ) : weightScore w (t+1) = weightScore w t + w (t+1) := by
  unfold weightScore
  rw [Finset.sum_Icc_succ_top (by omega)]
lemma ws_zero (w : ℕ → ℝ) : weightScore w 0 = 0 := by
  simp [weightScore]
lemma ws_cc (t : ℕ) : weightScore ccWeight t = if t = 0 then 0 else 1 := by
  induction t with
  | zero => simp [ws_zero]
  | succ t ih =>
    rw [ws_succ, ih]
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp [ccWeight]
    · have : ¬ (t + 1 ≤ 1) := by omega
      simp [ccWeight, this, show t ≠ 0 by omega]
lemma ws_tail (t : ℕ) :
    0 ≤ weightScore adamsSecondWeight t - weightScore ccWeight t ∧
      weightScore adamsSecondWeight t - weightScore ccWeight t + 1 ≤ max (t : ℝ) 1 := by
  induction t with
  | zero => simp [ws_zero]
  | succ t ih =>
    rw [ws_succ, ws_succ]
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp [ws_zero, ccWeight, adamsSecondWeight]
    · have h1 : ¬ (t + 1 ≤ 1) := by omega
      have ht : (1 : ℝ) ≤ t := by exact_mod_cast h
      have hmax : max (t : ℝ) 1 = t := max_eq_left ht
      rw [hmax] at ih
      have hmax2 : max ((t + 1 : ℕ) : ℝ) 1 = (t : ℝ) + 1 := by
        push_cast; exact max_eq_left (by linarith)
      rw [hmax2]
      simp only [ccWeight, adamsSecondWeight, h1, if_false]
      push_cast
      have e : ((t : ℝ) + 1 - 1) = t := by ring
      rw [e]
      have h2 : 0 < 1 / (t : ℝ) := by positivity
      have h3 : 1 / (t : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact ht
      constructor <;> nlinarith [ih.1, ih.2]
lemma ws_lin (n k : ℕ) (t : ℕ) :
    weightScore (obs24Weight n k) t =
      ((n : ℝ) * k - 1) * weightScore ccWeight t + weightScore adamsSecondWeight t := by
  unfold weightScore
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [obs24Weight, ccWeight, adamsSecondWeight]
  split_ifs <;> ring
def cov (E : Election V C) (W : Finset C) : ℕ := (Finset.univ.filter (fun i => E.sat W i ≠ 0)).card
lemma score_cc (E : Election V C) (W : Finset C) : E.thieleScore ccWeight W = cov E W := by
  unfold Election.thieleScore cov
  simp_rw [ws_cc]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all
lemma D_bounds (E : Election V C) (W : Finset C) (hW : W.card = E.k) :
    0 ≤ E.thieleScore adamsSecondWeight W - E.thieleScore ccWeight W ∧
      E.thieleScore adamsSecondWeight W - E.thieleScore ccWeight W ≤
        (Fintype.card V : ℝ) * ((E.k : ℝ) - 1) := by
  unfold Election.thieleScore
  rw [← Finset.sum_sub_distrib]
  have hk : (1 : ℝ) ≤ E.k := by exact_mod_cast E.one_le_k
  constructor
  · exact Finset.sum_nonneg (fun i _ => (ws_tail _).1)
  · have : ∀ i ∈ (Finset.univ : Finset V),
        weightScore adamsSecondWeight (E.sat W i) - weightScore ccWeight (E.sat W i) ≤
          (E.k : ℝ) - 1 := by
      intro i _
      have h := (ws_tail (E.sat W i)).2
      have hs : E.sat W i ≤ E.k := by
        unfold Election.sat; rw [← hW]; exact Finset.card_le_card Finset.inter_subset_right
      have hsR : (E.sat W i : ℝ) ≤ E.k := by exact_mod_cast hs
      have : max (E.sat W i : ℝ) 1 ≤ E.k := max_le hsR hk
      linarith
    have := Finset.sum_le_card_nsmul _ _ _ this
    simpa [nsmul_eq_mul] using this
lemma score_u (E : Election V C) (W : Finset C) :
    E.thieleScore (obs24Weight (Fintype.card V) E.k) W =
      ((Fintype.card V : ℝ) * E.k - 1) * E.thieleScore ccWeight W +
        E.thieleScore adamsSecondWeight W := by
  unfold Election.thieleScore
  simp_rw [ws_lin, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
lemma key (E : Election V C) (W W' : Finset C) (hW : W.card = E.k) (hW' : W'.card = E.k)
    (hlt : cov E W < cov E W') :
    E.thieleScore (obs24Weight (Fintype.card V) E.k) W <
      E.thieleScore (obs24Weight (Fintype.card V) E.k) W' := by
  rw [score_u, score_u]
  have h1 := D_bounds E W hW
  have h2 := D_bounds E W' hW'
  rw [score_cc] at h1 h2 ⊢
  rw [score_cc]
  have hc : (cov E W : ℝ) + 1 ≤ cov E W' := by exact_mod_cast hlt
  have hn : (0 : ℝ) < Fintype.card V := by
    obtain ⟨c⟩ : Nonempty C := by
      have := E.k_le_card; have := E.one_le_k
      exact Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i, _⟩ := E.supported c
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hk : (1 : ℝ) ≤ E.k := by exact_mod_cast E.one_le_k
  nlinarith
lemma mem_comp2 (E : Election V C) (w : ℕ → ℕ → ℝ) (W : Finset C) :
    W ∈ E.compositeThiele 2 w ↔ W ∈ E.thieleStage w 1 ∧ W ∈ E.thieleStage w 2 := by
  constructor
  · intro h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num)⟩
  · rintro ⟨h1, h2⟩ j hj
    have : j < 2 := by exact_mod_cast hj
    interval_cases j
    · exact h1
    · exact h2
lemma mem_comp1 (E : Election V C) (w : ℕ → ℕ → ℝ) (W : Finset C) :
    W ∈ E.compositeThiele 1 w ↔ W ∈ E.thieleStage w 1 := by
  constructor
  · intro h; exact h 0 (by norm_num)
  · intro h j hj
    have : j < 1 := by exact_mod_cast hj
    interval_cases j; exact h
theorem main (E : Election V C) :
    E.adamsAV = E.thieleRule (obs24Weight (Fintype.card V) E.k) := by
  ext W
  unfold Election.adamsAV Election.thieleRule
  rw [mem_comp2, mem_comp1]
  simp only [Election.thieleStage, argmaxOn, Set.mem_ofPred_eq, Election.sizeKCommittees,
    adamsAVSeq, if_true, one_ne_zero, if_false]
  constructor
  · rintro ⟨⟨hk, hcc⟩, -, ha2⟩
    refine ⟨hk, fun W' hW' => ?_⟩
    have hle : cov E W' ≤ cov E W := by
      have := hcc W' hW'
      rw [score_cc, score_cc] at this
      exact_mod_cast this
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (key E W' W hW' hk hlt).le
    · have hcceq : E.thieleScore ccWeight W' = E.thieleScore ccWeight W := by
        rw [score_cc, score_cc, heq]
      have hW'cc : ∀ W'' : Finset C, W''.card = E.k →
          E.thieleScore ccWeight W'' ≤ E.thieleScore ccWeight W' := by
        intro W'' h''; rw [hcceq]; exact hcc W'' h''
      have := ha2 W' ⟨hW', hW'cc⟩
      rw [score_u, score_u, hcceq]
      linarith
  · rintro ⟨hk, hmax⟩
    have hcc : ∀ W' : Finset C, W'.card = E.k →
        E.thieleScore ccWeight W' ≤ E.thieleScore ccWeight W := by
      intro W' hW'
      rw [score_cc, score_cc]
      by_contra hh; push Not at hh
      have hlt : cov E W < cov E W' := by exact_mod_cast hh
      have := key E W W' hk hW' hlt
      have := hmax W' hW'
      linarith
    refine ⟨⟨hk, hcc⟩, ⟨hk, hcc⟩, fun W' ⟨hW', hW'cc⟩ => ?_⟩
    have heq : E.thieleScore ccWeight W' = E.thieleScore ccWeight W :=
      le_antisymm (hcc W' hW') (hW'cc W hk)
    have := hmax W' hW'
    rw [score_u, score_u, heq] at this
    linarith
end BLQ_T17O
open BeyondLowerQuota
theorem solution {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (E : Election V C) :
    E.adamsAV = E.thieleRule (obs24Weight (Fintype.card V) E.k) :=
  BLQ_T17O.main E
