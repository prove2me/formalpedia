-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:33:12.040346+00:00
-- url     : https://prove2.me/submissions/c43b04c1-94c2-498c-8094-64872607509b

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto

-- ===== inlined module L41 =====

/-! # CT.L41 — milestone `lemma_4_1` (local name `ct_lemma_4_1`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

theorem l41_cprob_of_mem {Ω ι : Type} [Fintype Ω] (P : PMF Ω) (W : ι → Ω → Prop)
    (S : Finset ι) (i : ι) (hi : i ∈ S) (hpos : 0 < prob P (fun z => ∀ j ∈ S, W j z)) :
    cprob P (W i) (fun z => ∀ j ∈ S, W j z) = 1 := by
  unfold cprob
  have : prob P (fun z => W i z ∧ ∀ j ∈ S, W j z) = prob P (fun z => ∀ j ∈ S, W j z) :=
    prob_congr P (fun z _ => ⟨fun h => h.2, fun h => ⟨h i hi, h⟩⟩)
  rw [this, div_self hpos.ne']

theorem l41_greedy {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] (P : PMF Ω)
    (W : ι → Ω → Prop) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε) (hε1 : ε < 1)
    (hsucc : p ≤ prob P (fun z => ∀ i, W i z)) :
    ∀ m : ℕ, ∀ S : Finset ι, (Finset.univ \ S).card ≤ m →
      prob P (fun z => ∀ i ∈ S, W i z) ≤ (1 - ε) ^ S.card →
      ∃ S' : Finset ι, prob P (fun z => ∀ i ∈ S', W i z) ≤ (1 - ε) ^ S'.card ∧
        ∀ i, 1 - ε ≤ cprob P (W i) (fun z => ∀ j ∈ S', W j z) := by
  have hlow : ∀ S : Finset ι, p ≤ prob P (fun z => ∀ i ∈ S, W i z) := fun S =>
    hsucc.trans (prob_mono P (fun z h i _ => h i))
  intro m
  induction m with
  | zero =>
    intro S hS hpr
    refine ⟨S, hpr, fun i => ?_⟩
    have hi : i ∈ S := by
      by_contra hi
      have hmem : i ∈ Finset.univ \ S := by simp [hi]
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    rw [l41_cprob_of_mem P W S i hi (lt_of_lt_of_le hp (hlow S))]
    linarith
  | succ m ih =>
    intro S hS hpr
    by_cases hall : ∀ i, 1 - ε ≤ cprob P (W i) (fun z => ∀ j ∈ S, W j z)
    · exact ⟨S, hpr, hall⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hpos : 0 < prob P (fun z => ∀ j ∈ S, W j z) := lt_of_lt_of_le hp (hlow S)
      have hiS : i ∉ S := fun hiS => by
        rw [l41_cprob_of_mem P W S i hiS hpos] at hi; linarith
      apply ih (insert i S)
      · rw [Finset.card_univ_sdiff] at hS ⊢
        rw [Finset.card_insert_of_notMem hiS]
        omega
      · have hcongr : prob P (fun z => ∀ j ∈ insert i S, W j z) =
            prob P (fun z => W i z ∧ ∀ j ∈ S, W j z) :=
          prob_congr P (fun z _ => by simp)
        rw [hcongr, ← cprob_mul P (W i) _ hpos, Finset.card_insert_of_notMem hiS, pow_succ]
        have h1e : 0 ≤ 1 - ε := by linarith
        calc cprob P (W i) (fun z => ∀ j ∈ S, W j z) * prob P (fun z => ∀ j ∈ S, W j z)
            ≤ (1 - ε) * prob P (fun z => ∀ j ∈ S, W j z) :=
              mul_le_mul_of_nonneg_right hi.le hpos.le
          _ ≤ (1 - ε) * (1 - ε) ^ S.card := mul_le_mul_of_nonneg_left hpr h1e
          _ = (1 - ε) ^ S.card * (1 - ε) := by ring

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n)
    (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hsuccess : p ≤ prob e.P (fun z => ∀ i, e.wins i z)) :
    ∃ S : Finset (Fin n),
      (S.card : ℝ) ≤ Real.logb 2 (1 / p) / (-Real.logb 2 (1 - ε)) ∧
      p ≤ prob e.P (e.winsSet S) ∧
      ∀ i, 1 - ε ≤ cprob e.P (e.wins i) (e.winsSet S) := by
  obtain ⟨S, hS, hall⟩ := l41_greedy e.P (fun i z => e.wins i z) p ε hp hε hε1 hsuccess
    (Finset.univ \ (∅ : Finset (Fin n))).card ∅ le_rfl
    (by simpa using prob_le_one e.P (fun z => ∀ i ∈ (∅ : Finset (Fin n)), e.wins i z))
  have hlow : p ≤ prob e.P (e.winsSet S) :=
    hsuccess.trans (prob_mono e.P (fun z h i _ => h i))
  refine ⟨S, ?_, hlow, hall⟩
  have hpk : p ≤ (1 - ε) ^ S.card := hlow.trans hS
  have h1e : 0 < 1 - ε := by linarith
  have hL : 0 < -Real.logb 2 (1 - ε) := by
    have := Real.logb_neg (b := 2) (by norm_num) h1e (by linarith)
    linarith
  rw [le_div_iff₀ hL]
  have hlog : Real.logb 2 p ≤ Real.logb 2 ((1 - ε) ^ S.card) :=
    Real.logb_le_logb_of_le (by norm_num) hp hpk
  rw [Real.logb_pow] at hlog
  have : Real.logb 2 (1 / p) = -Real.logb 2 p := by
    rw [one_div, Real.logb_inv]
  rw [this]
  nlinarith
