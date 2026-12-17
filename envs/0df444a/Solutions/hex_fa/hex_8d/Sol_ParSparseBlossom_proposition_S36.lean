-- Prove2me | solution 1 for ParSparseBlossom.proposition_S36
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:55:01.071951+00:00
-- url     : https://prove2.me/submissions/5f724837-a27f-4044-a870-54646cb27c7e

import Mathlib
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom

namespace PSBS36

lemma target_ge (φmin q : ℝ) (hφ1 : φmin < 1) (hq0 : 0 < q) (k : ℕ) :
    φmin ≤ phiTarget φmin q k := by
  unfold phiTarget
  have : 0 ≤ (1 - φmin) * q ^ (k - 1) := mul_nonneg (by linarith) (pow_nonneg hq0.le _)
  linarith

lemma target_succ_lt (φmin q : ℝ) (hφ1 : φmin < 1) (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ)
    (hk : 1 ≤ k) : phiTarget φmin q (k + 1) < phiTarget φmin q k := by
  unfold phiTarget
  have e : k + 1 - 1 = (k - 1) + 1 := by omega
  rw [e, pow_succ]
  have h1 : 0 < q ^ (k - 1) := pow_pos hq0 _
  have h2 : 0 < 1 - φmin := by linarith
  have : (1 - φmin) * (q ^ (k - 1) * q) < (1 - φmin) * q ^ (k - 1) := by
    apply mul_lt_mul_of_pos_left _ h2
    nlinarith
  linarith

/-- An admissible buffer exists whenever `d > 0` and `φ ≥ φ̄_k`. -/
lemma exists_adm (φmin q : ℝ) (hφ0 : 0 < φmin) (hφ1 : φmin < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) (hk : 1 ≤ k) (d φ : ℝ) (hd : 0 < d) (hφ : phiTarget φmin q k ≤ φ) :
    ∃ b : ℕ, 0 < b ∧ SchedAdmissible φmin q k d φ b := by
  have hφpos : 0 < φ := lt_of_lt_of_le hφ0 ((target_ge φmin q hφ1 hq0 k).trans hφ)
  set g := φ - phiTarget φmin q (k + 1) with hg
  have hgpos : 0 < g := by
    have := target_succ_lt φmin q hφ1 hq0 hq1 k hk
    rw [hg]; linarith
  set B : ℝ := max d (max (2 * d / φ) ((φ + 2) * d / (g * φ))) with hB
  refine ⟨⌈B⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have hbB : B < ((⌈B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    have := Nat.le_ceil B
    linarith
  set b : ℝ := ((⌈B⌉₊ + 1 : ℕ) : ℝ) with hbdef
  have hb1 : d < b := lt_of_le_of_lt (le_max_left _ _) hbB
  have hb2 : 2 * d / φ < b :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hbB
  have hb3 : (φ + 2) * d / (g * φ) < b :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hbB
  have hbpos : 0 < b := lt_trans hd hb1
  refine ⟨hb1.le, ?_, ?_⟩
  · rw [div_lt_iff₀ hbpos]
    rw [div_lt_iff₀ hφpos] at hb2
    linarith
  · unfold PhiNext
    have hden : 0 < (φ + 1) * d + φ * b := by positivity
    have key : (φ + 2) * d / ((φ + 1) * d + φ * b) ≤ g := by
      rw [div_le_iff₀ hden]
      rw [div_lt_iff₀ (by positivity)] at hb3
      have hpos3 : 0 < g * (φ + 1) * d := mul_pos (mul_pos hgpos (by linarith)) hd
      nlinarith [hb3, hpos3]
    linarith

lemma schedB_spec (φmin q : ℝ) (k : ℕ) (d φ : ℝ)
    (h : ∃ b : ℕ, 0 < b ∧ SchedAdmissible φmin q k d φ b) :
    0 < schedB φmin q k d φ ∧ SchedAdmissible φmin q k d φ (schedB φmin q k d φ) := by
  classical
  unfold schedB
  rw [dif_pos h]
  exact Nat.find_spec h

lemma state_succ (φmin q wmax : ℝ) (k : ℕ) :
    schedD φmin q wmax (k + 2) = 3 * schedD φmin q wmax (k + 1) +
        4 * (schedB φmin q (k + 1) (schedD φmin q wmax (k + 1)) (schedPhi φmin q wmax (k + 1)) : ℝ) +
        2 * wmax ∧
      schedPhi φmin q wmax (k + 2) = PhiNext (schedD φmin q wmax (k + 1))
        (schedPhi φmin q wmax (k + 1))
        (schedB φmin q (k + 1) (schedD φmin q wmax (k + 1)) (schedPhi φmin q wmax (k + 1))) := by
  constructor <;> rfl

lemma invariant (φmin q wmax : ℝ) (hφ0 : 0 < φmin) (hφ1 : φmin < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hw : 0 < wmax) :
    ∀ j : ℕ, 0 < schedD φmin q wmax (j + 1) ∧
      phiTarget φmin q (j + 1) ≤ schedPhi φmin q wmax (j + 1) := by
  intro j
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · show 0 < wmax + 1; linarith
    · show phiTarget φmin q 1 ≤ 1
      unfold phiTarget; simp
  | succ j ih =>
    obtain ⟨hd, hφ⟩ := ih
    have hex := exists_adm φmin q hφ0 hφ1 hq0 hq1 (j + 1) (by omega) _ _ hd hφ
    obtain ⟨hbpos, hadm⟩ := schedB_spec φmin q (j + 1) _ _ hex
    obtain ⟨hD, hP⟩ := state_succ φmin q wmax j
    refine ⟨?_, ?_⟩
    · rw [hD]
      have : (0 : ℝ) ≤ (schedB φmin q (j + 1) (schedD φmin q wmax (j + 1))
          (schedPhi φmin q wmax (j + 1)) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [hP]
      exact hadm.2.2

end PSBS36

open PSBS36 in
/-- Proposition S36 (arXiv:2609.12262v1, p. 45), well-definedness of the finite-size parameter
schedule: for `0 < φ_min < 1`, `0 < q < 1` and `w_max > 0`, the recursively generated sequences
satisfy `φ_k ≥ φ̄_k ≥ φ_min` for every `k ≥ 1` (actual `φ_k` (S291), target `φ̄_k` (S285)), and at every
level the set of admissible positive integers `b^V_k` ((S288)-(S290)) is nonempty, so the smallest
admissible value exists. -/
theorem solution (φmin q wmax : ℝ) (hφ0 : 0 < φmin) (hφ1 : φmin < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hw : 0 < wmax) :
    ∀ k : ℕ, 1 ≤ k →
      phiTarget φmin q k ≤ schedPhi φmin q wmax k ∧ φmin ≤ phiTarget φmin q k ∧
      ∃ b : ℕ, 0 < b ∧
        SchedAdmissible φmin q k (schedD φmin q wmax k) (schedPhi φmin q wmax k) b := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hd, hφ⟩ := invariant φmin q wmax hφ0 hφ1 hq0 hq1 hw j
  exact ⟨hφ, target_ge φmin q hφ1 hq0 _,
    exists_adm φmin q hφ0 hφ1 hq0 hq1 (j + 1) (by omega) _ _ hd hφ⟩
