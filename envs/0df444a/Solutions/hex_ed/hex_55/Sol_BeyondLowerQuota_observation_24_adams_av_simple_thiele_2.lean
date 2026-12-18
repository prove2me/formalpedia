-- Prove2me | solution 2 for BeyondLowerQuota.observation_24_adams_av_simple_thiele
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:38:19.282486+00:00
-- url     : https://prove2.me/submissions/3bcf4ada-0ac8-4a17-b9d6-84b26a09ab52

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
open BeyondLowerQuota
namespace BLQ_O24
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
noncomputable def R (t : ℕ) : ℝ := ∑ s ∈ Finset.Icc 2 t, (1 / ((s : ℝ) - 1))
lemma ws_split (w : ℕ → ℝ) (t : ℕ) :
    weightScore w t = (if 1 ≤ t then w 1 else 0) + ∑ s ∈ Finset.Icc 2 t, w s := by
  unfold weightScore
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [if_pos (by omega : 1 ≤ t), ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ t), Finset.sum_insert (by simp)]; rfl
lemma ws_cc (t : ℕ) : weightScore ccWeight t = if 1 ≤ t then 1 else 0 := by
  rw [ws_split]
  have : ∑ s ∈ Finset.Icc 2 t, ccWeight s = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    simp only [Finset.mem_Icc] at hs
    simp [ccWeight, show ¬ s ≤ 1 by omega]
  rw [this, add_zero]
  simp [ccWeight]
lemma tail_eq (f : ℕ → ℝ) (hf : ∀ s, 2 ≤ s → f s = 1 / ((s : ℝ) - 1)) (t : ℕ) :
    ∑ s ∈ Finset.Icc 2 t, f s = R t := by
  unfold R
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_Icc] at hs
  exact hf s hs.1
lemma ws_obs (n k t : ℕ) :
    weightScore (obs24Weight n k) t = (n : ℝ) * k * (if 1 ≤ t then 1 else 0) + R t := by
  rw [ws_split, tail_eq]
  · split_ifs <;> simp [obs24Weight]
  · intro s hs; simp [obs24Weight, show ¬ s ≤ 1 by omega]
lemma ws_ad (t : ℕ) :
    weightScore adamsSecondWeight t = (if 1 ≤ t then 1 else 0) + R t := by
  rw [ws_split, tail_eq]
  · split_ifs <;> simp [adamsSecondWeight]
  · intro s hs; simp [adamsSecondWeight, show ¬ s ≤ 1 by omega]
lemma R_nonneg (t : ℕ) : 0 ≤ R t := by
  unfold R
  apply Finset.sum_nonneg
  intro s hs
  simp only [Finset.mem_Icc] at hs
  have : (2 : ℝ) ≤ s := by exact_mod_cast hs.1
  have : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  positivity
lemma R_le (t : ℕ) : R t ≤ ((t - 1 : ℕ) : ℝ) := by
  unfold R
  calc ∑ s ∈ Finset.Icc 2 t, (1 / ((s : ℝ) - 1)) ≤ ∑ s ∈ Finset.Icc 2 t, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        simp only [Finset.mem_Icc] at hs
        have : (2 : ℝ) ≤ s := by exact_mod_cast hs.1
        rw [div_le_one (by linarith)]
        linarith
    _ = ((t - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp only [nsmul_eq_mul, mul_one]
        congr 1
namespace E24
variable (E : Election V C)
noncomputable def covN (W : Finset C) : ℕ := (Finset.univ.filter (fun i => 1 ≤ E.sat W i)).card
noncomputable def Rs (W : Finset C) : ℝ := ∑ i : V, R (E.sat W i)
lemma cc_eq (W : Finset C) : E.thieleScore ccWeight W = (covN E W : ℝ) := by
  unfold Election.thieleScore covN
  simp_rw [ws_cc]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
lemma obs_eq (W : Finset C) :
    E.thieleScore (obs24Weight (Fintype.card V) E.k) W =
      (Fintype.card V : ℝ) * E.k * (covN E W : ℝ) + Rs E W := by
  unfold Election.thieleScore Rs
  simp_rw [ws_obs]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← cc_eq]
  unfold Election.thieleScore
  simp_rw [ws_cc]
lemma ad_eq (W : Finset C) :
    E.thieleScore adamsSecondWeight W = (covN E W : ℝ) + Rs E W := by
  unfold Election.thieleScore Rs
  simp_rw [ws_ad]
  rw [Finset.sum_add_distrib, ← cc_eq]
  unfold Election.thieleScore
  simp_rw [ws_cc]
lemma Rs_bounds (W : Finset C) (hW : W.card = E.k) :
    0 ≤ Rs E W ∧ Rs E W ≤ (Fintype.card V : ℝ) * ((E.k : ℝ) - 1) := by
  refine ⟨Finset.sum_nonneg (fun i _ => R_nonneg _), ?_⟩
  have hk := E.one_le_k
  have h1 : ∀ i, R (E.sat W i) ≤ (E.k : ℝ) - 1 := by
    intro i
    have hs : E.sat W i ≤ E.k := by
      unfold Election.sat; rw [← hW]; exact Finset.card_le_card Finset.inter_subset_right
    refine (R_le _).trans ?_
    have : ((E.sat W i - 1 : ℕ) : ℝ) ≤ ((E.k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    refine this.trans (le_of_eq ?_)
    rw [Nat.cast_sub hk]; simp
  calc Rs E W ≤ ∑ _i : V, ((E.k : ℝ) - 1) := Finset.sum_le_sum (fun i _ => h1 i)
    _ = (Fintype.card V : ℝ) * ((E.k : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
lemma card_V_pos (E' : Election V C) : 0 < Fintype.card V := by
  have hC : 0 < Fintype.card C := lt_of_lt_of_le E'.one_le_k E'.k_le_card
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp hC
  obtain ⟨i, -⟩ := E'.supported c
  exact Fintype.card_pos_iff.mpr ⟨i⟩
lemma gap (W W' : Finset C) (hW : W.card = E.k) (hW' : W'.card = E.k)
    (hlt : covN E W' < covN E W) :
    (Fintype.card V : ℝ) * E.k * (covN E W' : ℝ) + Rs E W' <
      (Fintype.card V : ℝ) * E.k * (covN E W : ℝ) + Rs E W := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_V_pos E
  have hk : (1 : ℝ) ≤ E.k := by exact_mod_cast E.one_le_k
  have h1 : (covN E W' : ℝ) + 1 ≤ covN E W := by exact_mod_cast hlt
  obtain ⟨a1, a2⟩ := Rs_bounds E W hW
  obtain ⟨b1, b2⟩ := Rs_bounds E W' hW'
  have hnk : 0 < (Fintype.card V : ℝ) * E.k := by positivity
  nlinarith
end E24
end BLQ_O24
open BLQ_O24 BLQ_O24.E24
theorem solution {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (E : Election V C) :
    E.adamsAV = E.thieleRule (obs24Weight (Fintype.card V) E.k) := by
  have h2 : ∀ j : ℕ, ((j : ℕ∞) < 2 ↔ j < 2) := fun j => by norm_cast
  have h1 : ∀ j : ℕ, ((j : ℕ∞) < 1 ↔ j < 1) := fun j => by norm_cast
  have hA : ∀ W, W ∈ E.adamsAV ↔
      (W ∈ argmaxOn E.sizeKCommittees (E.thieleScore ccWeight) ∧
        W ∈ argmaxOn (argmaxOn E.sizeKCommittees (E.thieleScore ccWeight))
          (E.thieleScore adamsSecondWeight)) := by
    intro W
    simp only [Election.adamsAV, Election.compositeThiele, Set.mem_ofPred_eq, h2]
    constructor
    · intro h
      have a := h 0 (by norm_num)
      have b := h 1 (by norm_num)
      simp only [Election.thieleStage, adamsAVSeq] at a b
      simpa using And.intro a b
    · rintro ⟨a, b⟩ j hj
      interval_cases j
      · simpa [Election.thieleStage, adamsAVSeq] using a
      · simpa [Election.thieleStage, adamsAVSeq] using b
  have hT : ∀ W, W ∈ E.thieleRule (obs24Weight (Fintype.card V) E.k) ↔
      W ∈ argmaxOn E.sizeKCommittees (E.thieleScore (obs24Weight (Fintype.card V) E.k)) := by
    intro W
    simp only [Election.thieleRule, Election.compositeThiele, Set.mem_ofPred_eq, h1]
    constructor
    · intro h; simpa [Election.thieleStage] using h 0 (by norm_num)
    · intro h j hj
      interval_cases j
      simpa [Election.thieleStage] using h
  ext W
  rw [hA, hT]
  simp only [argmaxOn, Set.mem_ofPred_eq, Election.sizeKCommittees]
  simp only [cc_eq, obs_eq, ad_eq]
  constructor
  · rintro ⟨⟨hWk, hcov⟩, -, hR⟩
    refine ⟨hWk, fun W' hW' => ?_⟩
    rcases lt_or_ge (covN E W') (covN E W) with hlt | hge
    · exact (gap E W W' hWk hW' hlt).le
    · have heq : covN E W' = covN E W := le_antisymm (by exact_mod_cast hcov W' hW') hge
      have := hR W' ⟨hW', fun W'' hW'' => by rw [heq]; exact hcov W'' hW''⟩
      rw [heq] at this ⊢
      linarith
  · rintro ⟨hWk, hmax⟩
    have hcov : ∀ W' : Finset C, W'.card = E.k → (covN E W' : ℝ) ≤ covN E W := by
      intro W' hW'
      by_contra hc
      push Not at hc
      have := gap E W' W hW' hWk (by exact_mod_cast hc)
      linarith [hmax W' hW']
    refine ⟨⟨hWk, hcov⟩, ⟨hWk, hcov⟩, fun W' ⟨hW', hcov'⟩ => ?_⟩
    have heq : (covN E W' : ℝ) = covN E W := le_antisymm (hcov W' hW') (hcov' W hWk)
    have := hmax W' hW'
    rw [heq] at this ⊢
    nlinarith
