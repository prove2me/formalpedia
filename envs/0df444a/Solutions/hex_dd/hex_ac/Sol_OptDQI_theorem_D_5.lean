-- Prove2me | solution 1 for OptDQI.theorem_D_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:34:21.839687+00:00
-- url     : https://prove2.me/submissions/547ed07d-225e-4314-bfd0-a04ecf5ab53c

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

open OptDQI
open Polynomial

namespace P2M_ddacaec2

variable {F : Type*} [Field F]

lemma degZ_of_ne {p : F[X]} (hp : p ≠ 0) : degZ p = (p.natDegree : ℤ) := by
  unfold degZ; simp [hp]

lemma degZ_zero' : degZ (0 : F[X]) = -1 := by
  unfold degZ; simp

lemma ne_zero_of_degZ_nonneg {p : F[X]} (h : 0 ≤ degZ p) : p ≠ 0 := by
  rintro rfl; rw [degZ_zero'] at h; omega

lemma degZ_nonneg_of_ne {p : F[X]} (hp : p ≠ 0) : 0 ≤ degZ p := by
  rw [degZ_of_ne hp]; positivity

lemma degZ_mod_lt (p : F[X]) {q : F[X]} (hq : q ≠ 0) : degZ (p % q) < degZ q := by
  rw [degZ_of_ne hq]
  by_cases h : p % q = 0
  · rw [h, degZ_zero']; omega
  · rw [degZ_of_ne h]
    have h1 := degree_mod_lt p hq
    rw [degree_eq_natDegree h, degree_eq_natDegree hq] at h1
    exact_mod_cast h1

lemma natDegree_div_of_lt {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlt : q.natDegree < p.natDegree) :
    (p / q) ≠ 0 ∧ ((p / q).natDegree : ℤ) = p.natDegree - q.natDegree := by
  have hdeg : degree q ≤ degree p := by
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq]; exact_mod_cast hlt.le
  have hne : p / q ≠ 0 := by
    intro h
    rw [Polynomial.div_eq_zero_iff hq] at h
    exact absurd h (not_lt.mpr hdeg)
  refine ⟨hne, ?_⟩
  have := degree_add_div hq hdeg
  rw [degree_eq_natDegree hp, degree_eq_natDegree hq, degree_eq_natDegree hne] at this
  have h2 : q.natDegree + (p / q).natDegree = p.natDegree := by exact_mod_cast this
  omega

lemma iterCycles_succ (A B : F[X]) (i : ℕ) :
    iterCycles A B (i + 1) = 2 * (((peeaQuot A B (i + 1)).natDegree : ℤ) + 1) +
      (degZ (peeaSeq A B (i + 1)) - degZ (peeaSeq A B (i + 2))) + quotDeg A B i := by
  simp only [iterCycles, stage1, stage2, stage3, stage4, degRed]
  ring

section Run

variable (A B : F[X]) (n : ℕ) (hA : degZ A = n) (hB : degZ B < n) (k : ℕ)
  (hrun : IsFullRun A B k)
include hA hB hrun

lemma run_ne : ∀ j ≤ k, peeaSeq A B j ≠ 0 := by
  intro j hj
  rcases j with _ | j
  · show A ≠ 0
    apply ne_zero_of_degZ_nonneg; rw [hA]; positivity
  · exact hrun.2 j (by omega)

lemma run_lt : ∀ j ≤ k, degZ (peeaSeq A B (j + 1)) < degZ (peeaSeq A B j) := by
  intro j hj
  rcases j with _ | j
  · show degZ B < degZ A
    rw [hA]; exact hB
  · show degZ (peeaSeq A B j % peeaSeq A B (j + 1)) < degZ (peeaSeq A B (j + 1))
    exact degZ_mod_lt _ (run_ne A B n hA hB k hrun (j + 1) hj)

lemma run_quot (i : ℕ) (hi : i + 1 ≤ k) :
    peeaQuot A B (i + 1) ≠ 0 ∧
      ((peeaQuot A B (i + 1)).natDegree : ℤ) =
        degZ (peeaSeq A B i) - degZ (peeaSeq A B (i + 1)) := by
  have h0 := run_ne A B n hA hB k hrun i (by omega)
  have h1 := run_ne A B n hA hB k hrun (i + 1) hi
  have hl := run_lt A B n hA hB k hrun i (by omega)
  rw [degZ_of_ne h0, degZ_of_ne h1] at hl ⊢
  have hl' : (peeaSeq A B (i + 1)).natDegree < (peeaSeq A B i).natDegree := by exact_mod_cast hl
  exact natDegree_div_of_lt h0 h1 hl'

lemma run_quotDeg (i : ℕ) (hi : i + 1 ≤ k) :
    quotDeg A B (i + 1) = degZ (peeaSeq A B i) - degZ (peeaSeq A B (i + 1)) := by
  obtain ⟨hne, hdeg⟩ := run_quot A B n hA hB k hrun i hi
  show degZ (peeaQuot A B (i + 1)) = _
  rw [degZ_of_ne hne, hdeg]

lemma run_formula : ∀ j, 1 ≤ j → j ≤ k →
    fullCycles A B j = 3 * degZ (peeaSeq A B 0) + degZ (peeaSeq A B 1) + 1 + 2 * (j : ℤ)
      - 2 * degZ (peeaSeq A B j) - degZ (peeaSeq A B (j + 1)) - degZ (peeaSeq A B (j - 1)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro hk
    have hq := (run_quot A B n hA hB k hrun 0 hk).2
    simp only [fullCycles, Finset.Icc_self, Finset.sum_singleton]
    rw [iterCycles_succ, hq]
    simp only [quotDeg]
    push_cast
    ring
  | succ j hj ih =>
    intro hk
    have ih' := ih (by omega)
    unfold fullCycles at ih' ⊢
    rw [Finset.sum_Icc_succ_top (by omega), ih', iterCycles_succ]
    have hq := (run_quot A B n hA hB k hrun j hk).2
    rw [hq]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [run_quotDeg A B n hA hB k hrun j' (by omega)]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

lemma run_decay : ∀ j, 1 ≤ j → j ≤ k →
    degZ (peeaSeq A B j) + j ≤ degZ (peeaSeq A B 1) + 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; push_cast; omega
  | succ j hj ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := run_lt A B n hA hB k hrun j (by omega)
    push_cast
    omega

lemma run_bound : fullCycles A B k ≤ 6 * n := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [fullCycles]
  · have hf := run_formula A B n hA hB k hrun k hk le_rfl
    have hz : peeaSeq A B (k + 1) = 0 := hrun.1
    rw [hz, degZ_zero'] at hf
    have h0 : peeaSeq A B 0 = A := rfl
    have h1 : peeaSeq A B 1 = B := rfl
    rw [h0, h1, hA] at hf
    have hdec := run_decay A B n hA hB k hrun k hk le_rfl
    rw [h1] at hdec
    have hlt := run_lt A B n hA hB k hrun (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at hlt
    have hnn := degZ_nonneg_of_ne (run_ne A B n hA hB k hrun k le_rfl)
    rw [hf]
    omega

end Run

/-- Fibonacci-type polynomials: `P 0 = 1`, `P 1 = X`, `P (j+2) = X * P (j+1) + P j`. -/
noncomputable def P : ℕ → F[X]
  | 0 => 1
  | 1 => X
  | (j + 2) => X * P (j + 1) + P j

lemma P_props (j : ℕ) :
    ((P j : F[X]).Monic ∧ (P j : F[X]).natDegree = j) ∧
      ((P (j + 1) : F[X]).Monic ∧ (P (j + 1) : F[X]).natDegree = j + 1) := by
  induction j with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show (1 : F[X]).Monic; exact monic_one
    · show (1 : F[X]).natDegree = 0; exact natDegree_one
    · show (X : F[X]).Monic; exact monic_X
    · show (X : F[X]).natDegree = 1; exact natDegree_X
  | succ j ih =>
    obtain ⟨⟨hm0, hd0⟩, ⟨hm1, hd1⟩⟩ := ih
    refine ⟨⟨hm1, hd1⟩, ?_⟩
    have hXm : (X * P (j + 1) : F[X]).Monic := monic_X.mul hm1
    have hXd : (X * P (j + 1) : F[X]).natDegree = j + 2 := by
      rw [natDegree_X_mul hm1.ne_zero, hd1]
    have hlt : degree (P j : F[X]) < degree (X * P (j + 1) : F[X]) := by
      rw [degree_eq_natDegree hm0.ne_zero, degree_eq_natDegree hXm.ne_zero, hd0, hXd]
      exact_mod_cast (by omega : j < j + 2)
    show (X * P (j + 1) + P j : F[X]).Monic ∧ (X * P (j + 1) + P j : F[X]).natDegree = j + 1 + 1
    refine ⟨hXm.add_of_left hlt, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt hlt, hXd]

lemma P_monic (j : ℕ) : (P j : F[X]).Monic := (P_props j).1.1
lemma P_natDegree (j : ℕ) : (P j : F[X]).natDegree = j := (P_props j).1.2
lemma P_ne (j : ℕ) : (P j : F[X]) ≠ 0 := (P_monic j).ne_zero
lemma P_degZ (j : ℕ) : degZ (P j : F[X]) = j := by
  rw [degZ_of_ne (P_ne j), P_natDegree]

lemma P_mod (j : ℕ) : (P (j + 2) : F[X]) % P (j + 1) = P j := by
  rw [← modByMonic_eq_mod _ (P_monic (j + 1))]
  have hlt : degree (P j : F[X]) < degree (P (j + 1) : F[X]) := by
    rw [degree_eq_natDegree (P_ne j), degree_eq_natDegree (P_ne (j + 1)), P_natDegree, P_natDegree]
    exact_mod_cast (by omega : j < j + 1)
  have h := div_modByMonic_unique (f := (P (j + 2) : F[X])) (g := P (j + 1)) X (P j)
    (P_monic (j + 1)) ⟨by show P j + P (j + 1) * X = X * P (j + 1) + P j; ring, hlt⟩
  exact h.2

lemma P_coprime (j : ℕ) : IsCoprime (P (j + 1) : F[X]) (P j) := by
  induction j with
  | zero =>
    show IsCoprime (X : F[X]) 1
    exact isCoprime_one_right
  | succ j ih =>
    show IsCoprime (X * P (j + 1) + P j : F[X]) (P (j + 1))
    rw [add_comm]
    exact ih.symm.add_mul_right_left X

lemma P_seq (n : ℕ) : ∀ j, j + 1 ≤ n →
    peeaSeq (P n : F[X]) (P (n - 1)) j = P (n - j) ∧
      peeaSeq (P n : F[X]) (P (n - 1)) (j + 1) = P (n - (j + 1)) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨_, h1⟩ := ih (by omega)
    obtain ⟨h0, _⟩ := ih (by omega)
    refine ⟨h1, ?_⟩
    show peeaSeq (P n : F[X]) (P (n - 1)) j % peeaSeq (P n : F[X]) (P (n - 1)) (j + 1) = _
    rw [h0, h1]
    obtain ⟨m, hm⟩ : ∃ m, n - j = m + 2 := ⟨n - j - 2, by omega⟩
    have e1 : n - (j + 1) = m + 1 := by omega
    have e2 : n - (j + 1 + 1) = m := by omega
    rw [hm, e1, e2, P_mod]

end P2M_ddacaec2

open P2M_ddacaec2 in
theorem solution {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (∀ A B : F[X], degZ A = n → degZ B < n → ∀ k : ℕ, IsFullRun A B k →
      fullCycles A B k ≤ 6 * n) ∧
    (∃ A B : F[X], degZ A = n ∧ degZ B < n ∧ IsCoprime A B ∧
      ∃ k : ℕ, IsFullRun A B k ∧ fullCycles A B k = 6 * n) := by
  refine ⟨fun A B hA hB k hrun => run_bound A B n hA hB k hrun, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, 0, ?_, ?_, isCoprime_one_left, 0, ⟨rfl, fun i hi => absurd hi (by omega)⟩, ?_⟩
    · rw [degZ_of_ne one_ne_zero]; simp
    · rw [degZ_zero']; norm_num
    · simp [fullCycles]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hseq := P_seq (F := F) (m + 1)
    simp only [Nat.add_sub_cancel] at hseq
    have hAdeg : degZ (P (m + 1) : F[X]) = ((m + 1 : ℕ) : ℤ) := P_degZ (m + 1)
    have hBdeg : degZ (P m : F[X]) < ((m + 1 : ℕ) : ℤ) := by rw [P_degZ]; omega
    have hlast : peeaSeq (P (m + 1) : F[X]) (P m) (m + 1 + 1) = 0 := by
      show peeaSeq (P (m + 1) : F[X]) (P m) m % peeaSeq (P (m + 1) : F[X]) (P m) (m + 1) = 0
      obtain ⟨h0, h1⟩ := hseq m le_rfl
      rw [h0, h1]
      have e1 : m + 1 - m = 1 := by omega
      have e2 : m + 1 - (m + 1) = 0 := by omega
      rw [e1, e2]
      show (X : F[X]) % 1 = 0
      exact EuclideanDomain.mod_one _
    have hrun : IsFullRun (P (m + 1) : F[X]) (P m) (m + 1) := by
      refine ⟨hlast, fun i hi => ?_⟩
      rw [(hseq i hi).2]
      exact P_ne _
    refine ⟨P (m + 1), P m, hAdeg, hBdeg, P_coprime m, m + 1, hrun, ?_⟩
    have hf := run_formula (P (m + 1) : F[X]) (P m) (m + 1) hAdeg hBdeg (m + 1) hrun (m + 1)
      (by omega) le_rfl
    rw [hf, hlast, degZ_zero']
    have h0 : peeaSeq (P (m + 1) : F[X]) (P m) 0 = P (m + 1) := rfl
    have h1 : peeaSeq (P (m + 1) : F[X]) (P m) 1 = P m := rfl
    have hn' : peeaSeq (P (m + 1) : F[X]) (P m) (m + 1) = P 0 := by
      rw [(hseq m le_rfl).2]; simp
    have hn1 : peeaSeq (P (m + 1) : F[X]) (P m) (m + 1 - 1) = P 1 := by
      rw [Nat.add_sub_cancel, (hseq m le_rfl).1]
      congr 1; omega
    rw [h0, h1, hn', hn1, P_degZ, P_degZ, P_degZ, P_degZ]
    push_cast
    ring
