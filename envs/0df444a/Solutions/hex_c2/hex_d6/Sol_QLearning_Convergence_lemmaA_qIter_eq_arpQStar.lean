-- Prove2me | solution 1 for QLearning.Convergence.lemmaA_qIter_eq_arpQStar
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:40.693603+00:00
-- url     : https://prove2.me/submissions/bec01b79-b6dc-4271-bc7a-4690f89ad9a7

import Mathlib
import Definitions.hex_19.hex_7f.Def_QLearning_Convergence_Setting

open MeasureTheory ProbabilityTheory Filter Topology
open QLearning.Convergence Finset

section

variable {X A : Type} [DecidableEq X] [DecidableEq A]
    (xs : ℕ → X) (as : ℕ → A) (αs : ℕ → ℝ)

private lemma pass_step (n k : ℕ) (hk : k ≤ n) (x : X) (a : A) :
    (∏ j ∈ (Ioc k (n + 1)).filter (fun j => xs j = x ∧ as j = a), (1 - αs j)) =
      (1 - visitRate xs as αs x a (n + 1)) *
        ∏ j ∈ (Ioc k n).filter (fun j => xs j = x ∧ as j = a), (1 - αs j) := by
  have hI : Ioc k (n + 1) = insert (n + 1) (Ioc k n) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  rw [hI, prod_filter, prod_insert (by simp), prod_filter]
  by_cases h : xs (n + 1) = x ∧ as (n + 1) = a <;> simp [visitRate, h]

private lemma absorb_step (n : ℕ) (x : X) (a : A) :
    arpAbsorb xs as αs (n + 1) x a =
      (1 - visitRate xs as αs x a (n + 1)) * arpAbsorb xs as αs n x a := by
  have hI (m : ℕ) : Icc 1 m = Ioc 0 m := Icc_succ_left_eq_Ioc _ _
  unfold arpAbsorb
  rw [hI, hI]
  exact pass_step xs as αs n 0 (Nat.zero_le _) x a

private lemma old_weight_step (n k : ℕ) (hk : k ≤ n) (x : X) (a : A) :
    arpWeight xs as αs (n + 1) x a k =
      (1 - visitRate xs as αs x a (n + 1)) * arpWeight xs as αs n x a k := by
  unfold arpWeight
  rw [pass_step xs as αs n k hk x a]
  simp only [hk, Nat.le_succ_of_le hk, true_and]
  split
  · exact mul_left_comm _ _ _
  · exact (mul_zero _).symm

private lemma top_weight (n : ℕ) (x : X) (a : A) :
    arpWeight xs as αs (n + 1) x a (n + 1) = visitRate xs as αs x a (n + 1) := by
  simp [arpWeight, visitRate]

variable (γ : ℝ) (Q0 : X → A → ℝ) (ys : ℕ → X) (rs : ℕ → ℝ)

private lemma replay_step (π : X → ℕ → A) (n : ℕ) (x : X) (a : A) :
    arpQ γ Q0 xs as ys rs αs π (n + 1) x a =
      (1 - visitRate xs as αs x a (n + 1)) * arpQ γ Q0 xs as ys rs αs π n x a +
        visitRate xs as αs x a (n + 1) *
          (rs (n + 1) + γ * arpQ γ Q0 xs as ys rs αs π n (ys (n + 1)) (π (ys (n + 1)) n)) := by
  have hold (i : Fin n) := old_weight_step xs as αs n (i.val + 1) i.isLt x a
  conv_rhs => rw [arpQ]
  rw [arpQ, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, hold, top_weight, absorb_step,
    mul_assoc, ← Finset.mul_sum]
  ring

variable [Fintype A] [Nonempty A]

private lemma iterate_step (n : ℕ) (x : X) (a : A) :
    qIter γ Q0 xs as ys rs αs (n + 1) x a =
      (1 - visitRate xs as αs x a (n + 1)) * qIter γ Q0 xs as ys rs αs n x a +
        visitRate xs as αs x a (n + 1) *
          (rs (n + 1) + γ * vmax (qIter γ Q0 xs as ys rs αs n) (ys (n + 1))) := by
  rw [qIter_succ]
  have he : (xs (n + 1) = x ∧ as (n + 1) = a) ↔ (x = xs (n + 1) ∧ a = as (n + 1)) :=
    and_congr eq_comm eq_comm
  by_cases h : x = xs (n + 1) ∧ a = as (n + 1) <;> simp [visitRate, he, h]

end

theorem solution {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Nonempty A]
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (Q0 : X → A → ℝ)
    (xs : ℕ → X) (as : ℕ → A) (ys : ℕ → X) (rs : ℕ → ℝ) (αs : ℕ → ℝ)
    (hα : ∀ n, 0 ≤ αs n ∧ αs n < 1) :
    ∀ (n : ℕ) (x : X) (a : A),
      qIter γ Q0 xs as ys rs αs n x a = arpQStar γ Q0 xs as ys rs αs n x a := by
  have hbound (π : X → ℕ → A) (n : ℕ) (x : X) (a : A) :
      arpQ γ Q0 xs as ys rs αs π n x a ≤ qIter γ Q0 xs as ys rs αs n x a := by
    induction n generalizing x a with
    | zero =>
      rw [arpQ]
      simp [arpAbsorb]
    | succ n ih =>
      rw [replay_step, iterate_step]
      have hr : 0 ≤ visitRate xs as αs x a (n + 1) ∧ visitRate xs as αs x a (n + 1) < 1 := by
        unfold visitRate
        split
        · exact hα _
        · exact ⟨le_rfl, zero_lt_one⟩
      refine add_le_add (mul_le_mul_of_nonneg_left (ih x a) (sub_nonneg.mpr hr.2.le))
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((ih _ _).trans ?_) hγ0.le)) hr.1)
      exact Finset.le_sup' _ (mem_univ _)
  have hmax (y : X) (m : ℕ) : ∃ b, vmax (qIter γ Q0 xs as ys rs αs m) y =
      qIter γ Q0 xs as ys rs αs m y b := by
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' univ_nonempty
      (qIter γ Q0 xs as ys rs αs m y)
    exact ⟨b, hb⟩
  choose π hπ using hmax
  have hgreedy (n : ℕ) (x : X) (a : A) :
      arpQ γ Q0 xs as ys rs αs π n x a = qIter γ Q0 xs as ys rs αs n x a := by
    induction n generalizing x a with
    | zero =>
      rw [arpQ]
      simp [arpAbsorb]
    | succ n ih =>
      rw [replay_step, iterate_step, ih, ih, hπ]
  intro n x a
  unfold arpQStar
  symm
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun p => hbound p n x a) ?_
  intro w hw
  exact ⟨π, by rw [hgreedy]; exact hw⟩
