-- Prove2me | solution 1 for KawasakiSOS.Threshold.consecutive_stages_slide
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:58:11.005606+00:00
-- url     : https://prove2.me/submissions/eb03c211-1f22-4422-a9dd-af9f1a74c0ad

import Mathlib
import Definitions.hex_12.hex_2f.Def_KawasakiSOS_Threshold_Stage
import Definitions.hex_d7.hex_37.Def_KawasakiSOS_Threshold_stageOf
import Definitions.hex_cc.hex_cb.Def_KawasakiSOS_Threshold_IsSlide
import Definitions.hex_95.hex_0b.Def_KawasakiSOS_Threshold_IsAdjacentPair

open KawasakiSOS.Threshold

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P2M_cf16a2e3

variable {k : ℕ} [NeZero k]

def F (p0 : ZMod k) (n : ℤ) : ZMod k := p0 + (n : ZMod k)

lemma F_eq_F_iff (p0 : ZMod k) (L : ℤ) {m n : ℤ} (hm1 : L ≤ m) (hm2 : m < L + k) (hn1 : L ≤ n)
    (hn2 : n < L + k) : F p0 m = F p0 n ↔ m = n := by
  unfold F
  rw [add_right_inj, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  · rintro rfl; simp

lemma F_rep (p0 : ZMod k) (L : ℤ) (x : ZMod k) : ∃ n, L ≤ n ∧ n < L + k ∧ x = F p0 n := by
  refine ⟨L + ((x - p0 - (L : ZMod k)).val : ℤ), by omega, ?_, ?_⟩
  · have := ZMod.val_lt (x - p0 - (L : ZMod k)); omega
  · unfold F; push_cast; rw [ZMod.natCast_zmod_val]; ring

lemma F_sub_one (p0 : ZMod k) (A : ℤ) : F p0 A - 1 = F p0 (A - 1) := by
  unfold F; push_cast; ring
lemma F_add_one (p0 : ZMod k) (A : ℤ) : F p0 A + 1 = F p0 (A + 1) := by
  unfold F; push_cast; ring
lemma F_add_two (p0 : ZMod k) (A : ℤ) : F p0 A + 2 = F p0 (A + 2) := by
  unfold F; push_cast; ring
lemma F_add_k (p0 : ZMod k) (A : ℤ) : F p0 (A + k) = F p0 A := by
  unfold F; push_cast; simp

/-- difference of two `F`s that differ by one -/
lemma F_diff_one (p0 : ZMod k) (A B : ℤ) (h : B = A + 1) : F p0 B - F p0 A = 1 := by
  subst h; unfold F; push_cast; ring

lemma stage_eq (p0 : ZMod k) (A B A' B' : ℤ) (h1 : A = A') (h2 : B = B') :
    (⟨F p0 A, F p0 B⟩ : Stage k) = ⟨F p0 A', F p0 B'⟩ := by
  subst h1 h2; rfl



lemma slideA_fwd (hk : 6 ≤ k) (p0 : ZMod k) (A B A' B' : ℤ) (hA' : A' = A + 1) (hB' : B' = B)
    (h1 : A + 3 < B) (h2 : B < A + k - 1) :
    IsSlide (⟨F p0 A, F p0 B⟩ : Stage k) ⟨F p0 A', F p0 B'⟩ := by
  subst A' B'
  refine ⟨Or.inl ⟨Or.inl (F_add_one p0 A).symm, rfl⟩, F p0 (A + 3), F p0 (A - 1), ?_, ?_⟩
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 1) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 1)]
    omega
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 1) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 1)]
    omega

lemma slideA_bwd (hk : 6 ≤ k) (p0 : ZMod k) (A B A' B' : ℤ) (hA' : A' = A - 1) (hB' : B' = B)
    (h1 : A + 2 < B) (h2 : B < A + k - 2) :
    IsSlide (⟨F p0 A, F p0 B⟩ : Stage k) ⟨F p0 A', F p0 B'⟩ := by
  subst A' B'
  refine ⟨Or.inl ⟨Or.inr (F_sub_one p0 A).symm, rfl⟩, F p0 (A - 2), F p0 (A + 2), ?_, ?_⟩
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 2) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 2)]
    omega
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 2) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 2)]
    omega

lemma slideB_fwd (hk : 6 ≤ k) (p0 : ZMod k) (A B A' B' : ℤ) (hA' : A' = A) (hB' : B' = B + 1)
    (h1 : A + 2 < B) (h2 : B + 1 < A + k - 1) :
    IsSlide (⟨F p0 A, F p0 B⟩ : Stage k) ⟨F p0 A', F p0 B'⟩ := by
  subst A' B'
  refine ⟨Or.inr (Or.inl ⟨rfl, Or.inl (F_add_one p0 B).symm⟩), F p0 (B + 1), F p0 B, ?_, ?_⟩
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 1) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 1)]
    omega
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 1) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 1)]
    omega

lemma slideB_bwd (hk : 6 ≤ k) (p0 : ZMod k) (A B A' B' : ℤ) (hA' : A' = A) (hB' : B' = B - 1)
    (h1 : A + 2 < B - 1) (h2 : B < A + k - 1) :
    IsSlide (⟨F p0 A, F p0 B⟩ : Stage k) ⟨F p0 A', F p0 B'⟩ := by
  subst A' B'
  refine ⟨Or.inr (Or.inl ⟨rfl, Or.inr (F_sub_one p0 B).symm⟩), F p0 (B - 1), F p0 B, ?_, ?_⟩
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 1) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 1)]
    omega
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 1) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 1)]
    omega

lemma arcU_empty (hk : 6 ≤ k) (p0 : ZMod k) (A B : ℤ) (hB : B = A + 3) :
    arcU (⟨F p0 A, F p0 B⟩ : Stage k) = ∅ := by
  have : Fact (1 < k) := ⟨by omega⟩
  have h : F p0 B - (F p0 A + 2) = 1 := by
    rw [F_add_two]; exact F_diff_one p0 _ _ (by omega)
  simp only [arcU]
  rw [h, ZMod.val_one]
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

lemma arcT_empty (hk : 6 ≤ k) (p0 : ZMod k) (A B : ℤ) (hB : B = A - 2 + k) :
    arcT (⟨F p0 A, F p0 B⟩ : Stage k) = ∅ := by
  have : Fact (1 < k) := ⟨by omega⟩
  have h : F p0 A - 1 - F p0 B = 1 := by
    rw [F_sub_one, show B = (A - 2) + k by omega, F_add_k]; exact F_diff_one p0 _ _ (by omega)
  simp only [arcT]
  rw [h, ZMod.val_one]
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

lemma blockU_fwd (hk : 6 ≤ k) (p0 : ZMod k) (A B A' B' : ℤ) (hB : B = A + 3) (hA' : A' = A + 1)
    (hB' : B' = A + 4) :
    IsSlide (⟨F p0 A, F p0 B⟩ : Stage k) ⟨F p0 A', F p0 B'⟩ := by
  subst A' B' B
  refine ⟨Or.inr (Or.inr ⟨Or.inl ⟨(F_add_one p0 A).symm, ?_⟩,
    Or.inl ⟨arcU_empty hk p0 _ _ rfl, arcU_empty hk p0 _ _ (by ring)⟩⟩),
    F p0 (A + 4), F p0 (A - 1), ?_, ?_⟩
  · rw [F_add_one]; ring_nf
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 1) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 1)]
    omega
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 1) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 1)]
    omega

lemma blockU_bwd (hk : 6 ≤ k) (p0 : ZMod k) (A B A' B' : ℤ) (hB : B = A + 3) (hA' : A' = A - 1)
    (hB' : B' = A + 2) :
    IsSlide (⟨F p0 A, F p0 B⟩ : Stage k) ⟨F p0 A', F p0 B'⟩ := by
  subst A' B' B
  refine ⟨Or.inr (Or.inr ⟨Or.inr ⟨(F_sub_one p0 A).symm, ?_⟩,
    Or.inl ⟨arcU_empty hk p0 _ _ rfl, arcU_empty hk p0 _ _ (by ring)⟩⟩),
    F p0 (A - 2), F p0 (A + 3), ?_, ?_⟩
  · rw [F_sub_one]; ring_nf
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 2) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 2)]
    omega
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 2) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 2)]
    omega

/-- T-mode block slide, written with the representative `B = A - 2` (not `A - 2 + k`). -/
lemma blockT_bwd_aux (hk : 6 ≤ k) (p0 : ZMod k) (A : ℤ) :
    IsSlide (⟨F p0 A, F p0 (A - 2)⟩ : Stage k) ⟨F p0 (A - 1), F p0 (A - 3)⟩ := by
  refine ⟨Or.inr (Or.inr ⟨Or.inr ⟨(F_sub_one p0 A).symm, ?_⟩,
    Or.inr ⟨?_, ?_⟩⟩), F p0 (A - 3), F p0 (A + 2), ?_, ?_⟩
  · rw [F_sub_one]; ring_nf
  · have := arcT_empty hk p0 A (A - 2 + k) rfl; rwa [F_add_k] at this
  · have := arcT_empty hk p0 (A - 1) (A - 1 - 2 + k) rfl
    rwa [F_add_k, show A - 1 - 2 = A - 3 by ring] at this
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 3) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 3)]
    omega
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 3) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 3)]
    omega

lemma blockT_fwd_aux (hk : 6 ≤ k) (p0 : ZMod k) (A : ℤ) :
    IsSlide (⟨F p0 A, F p0 (A - 2)⟩ : Stage k) ⟨F p0 (A + 1), F p0 (A - 1)⟩ := by
  refine ⟨Or.inr (Or.inr ⟨Or.inl ⟨(F_add_one p0 A).symm, ?_⟩,
    Or.inr ⟨?_, ?_⟩⟩), F p0 (A + 3), F p0 (A - 2), ?_, ?_⟩
  · rw [F_add_one]; ring_nf
  · have := arcT_empty hk p0 A (A - 2 + k) rfl; rwa [F_add_k] at this
  · have := arcT_empty hk p0 (A + 1) (A + 1 - 2 + k) rfl
    rwa [F_add_k, show A + 1 - 2 = A - 1 by ring] at this
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 2) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 2)]
    omega
  · ext x
    obtain ⟨n, hn1, hn2, rfl⟩ := F_rep p0 (A - 2) x
    simp only [windows, windowA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      F_sub_one, F_add_one, F_add_two]
    simp (disch := omega) only [F_eq_F_iff p0 (A - 2)]
    omega

lemma blockT_bwd (hk : 6 ≤ k) (p0 : ZMod k) (A B A' B' : ℤ) (hB : B = A - 2 + k)
    (hA' : A' = A - 1) (hB' : B' = A - 3 + k) :
    IsSlide (⟨F p0 A, F p0 B⟩ : Stage k) ⟨F p0 A', F p0 B'⟩ := by
  subst A' B' B
  rw [F_add_k, F_add_k]
  exact blockT_bwd_aux hk p0 A

lemma blockT_fwd (hk : 6 ≤ k) (p0 : ZMod k) (A B A' B' : ℤ) (hB : B = A - 2 + k)
    (hA' : A' = A + 1) (hB' : B' = A - 1 + k) :
    IsSlide (⟨F p0 A, F p0 B⟩ : Stage k) ⟨F p0 A', F p0 B'⟩ := by
  subst A' B' B
  rw [F_add_k, F_add_k]
  exact blockT_fwd_aux hk p0 A

lemma mode (hk : 6 ≤ k) (p0 : ZMod k) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k - 1) :
    (b - a ≤ 2 ∧ stageOf k p0 a b = ⟨F p0 a, F p0 ((a : ℤ) + 3)⟩) ∨
    (3 ≤ b - a ∧ 2 ≤ a + k - b ∧ stageOf k p0 a b = ⟨F p0 a, F p0 b⟩) ∨
    (a = 0 ∧ b = k - 1 ∧ stageOf k p0 a b = ⟨F p0 1, F p0 ((k : ℤ) - 1)⟩) := by
  unfold stageOf
  split_ifs with h1 h2
  · exact Or.inr (Or.inl ⟨h1.1, h1.2, by simp [F]⟩)
  · refine Or.inl ⟨h2, ?_⟩
    simp only [F, Int.cast_natCast]
    push_cast; ring_nf
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    simp only [F, Int.cast_one]
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast; ring_nf

end P2M_cf16a2e3

open P2M_cf16a2e3 in
theorem solution {k : ℕ} [NeZero k] (hk : 6 ≤ k) (p0 : ZMod k) (q q' : ℕ × ℕ) (hq : q.1 ≤ q.2) (hq' : q'.1 ≤ q'.2) (hqk : q.2 ≤ k - 1) (hqk' : q'.2 ≤ k - 1) (hadj : IsAdjacentPair q q') :
    stageOf k p0 q'.1 q'.2 = stageOf k p0 q.1 q.2 ∨
      IsSlide (stageOf k p0 q.1 q.2) (stageOf k p0 q'.1 q'.2) := by
  obtain ⟨a, b⟩ := q
  obtain ⟨a', b'⟩ := q'
  simp only at hq hq' hqk hqk' ⊢
  unfold IsAdjacentPair at hadj
  simp only at hadj
  rcases mode hk p0 a b hq hqk with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, h2, e1⟩ <;>
  rcases mode hk p0 a' b' hq' hqk' with ⟨h3, e2⟩ | ⟨h3, h4, e2⟩ | ⟨h3, h4, e2⟩ <;>
  rw [e1, e2] <;>
  rcases hadj with ⟨h5, h6 | h6⟩ | ⟨h5, h6 | h6⟩ <;>
  first
  | (exfalso; omega)
  | (left; apply stage_eq <;> omega)
  | (right; apply slideA_fwd hk <;> omega)
  | (right; apply slideA_bwd hk <;> omega)
  | (right; apply slideB_fwd hk <;> omega)
  | (right; apply slideB_bwd hk <;> omega)
  | (right; apply blockU_fwd hk <;> omega)
  | (right; apply blockU_bwd hk <;> omega)
  | (right; apply blockT_fwd hk <;> omega)
  | (right; apply blockT_bwd hk <;> omega)
