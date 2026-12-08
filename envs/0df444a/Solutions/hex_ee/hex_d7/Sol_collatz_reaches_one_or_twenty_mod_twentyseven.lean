-- Prove2me | solution 1 for collatz_reaches_one_or_twenty_mod_twentyseven
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:28:42.683794+00:00
-- url     : https://prove2.me/submissions/ec621768-e3d8-4c1c-9b28-ef5a4426fd8d

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Function.Iterate

private def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3*n+1) / 2

private def evenEdge (r : ℕ) : ℕ := (14*r)%27
private def oddEdge (r : ℕ) : ℕ := (14*(3*r+1))%27

private theorem evenTransition (n : ℕ) (h : n%2 = 0) :
    shortcut n % 27 = evenEdge (n%27) := by
  unfold shortcut evenEdge
  rw [if_pos h]
  omega

private theorem oddTransition (n : ℕ) (h : n%2 ≠ 0) :
    shortcut n % 27 = oddEdge (n%27) := by
  unfold shortcut oddEdge
  rw [if_neg h]
  omega

private def weight (r : ℕ) : ℕ :=
  if r=8 ∨ r=17 then 16 else
  if r=2 ∨ r=4 ∨ r=5 ∨ r=11 ∨ r=14 ∨ r=22 ∨ r=23 then 28 else 49

private theorem weightedEdges : ∀ r : Fin 27, r.val ≠ 20 → r.val ≠ 26 →
    ((evenEdge r.val ≠ 20 → evenEdge r.val ≠ 26 →
        weight (evenEdge r.val) < 2*weight r.val) ∧
      (oddEdge r.val ≠ 20 → oddEdge r.val ≠ 26 →
        5*weight (oddEdge r.val) < 3*weight r.val)) := by
  decide

private theorem shortcutPos (n : ℕ) (hn : 0<n) : 0 < shortcut n := by
  unfold shortcut
  split <;> omega

private theorem weightStrictDrop (n : ℕ) (hn : 3 ≤ n)
    (h20 : n%27 ≠ 20) (h26 : n%27 ≠ 26)
    (hnext20 : shortcut n%27 ≠ 20) (hnext26 : shortcut n%27 ≠ 26) :
    shortcut n * weight (shortcut n%27) < n * weight (n%27) := by
  let r : Fin 27 := ⟨n%27, Nat.mod_lt _ (by decide)⟩
  have he := weightedEdges r h20 h26
  by_cases hp : n%2=0
  · have hw : weight (shortcut n%27) < 2*weight (n%27) := by
      rw [evenTransition n hp] at hnext20 hnext26 ⊢
      exact he.1 hnext20 hnext26
    have heq : shortcut n * 2 = n := by unfold shortcut; rw [if_pos hp]; omega
    calc
      shortcut n * weight (shortcut n%27) < shortcut n * (2 * weight (n%27)) :=
        Nat.mul_lt_mul_of_pos_left hw (shortcutPos n (by omega))
      _ = n * weight (n%27) := by rw [← Nat.mul_assoc,heq]
  · have hw : 5 * weight (shortcut n%27) < 3 * weight (n%27) := by
      rw [oddTransition n hp] at hnext20 hnext26 ⊢
      exact he.2 hnext20 hnext26
    have hstep : 3*shortcut n ≤ 5*n := by unfold shortcut; rw [if_neg hp]; omega
    apply Nat.lt_of_mul_lt_mul_left (a := 3)
    calc
      3 * (shortcut n * weight (shortcut n%27)) =
          (3 * shortcut n) * weight (shortcut n%27) := by rw [Nat.mul_assoc]
      _ ≤ (5*n) * weight (shortcut n%27) := Nat.mul_le_mul_right _ hstep
      _ = n * (5 * weight (shortcut n%27)) := by ac_rfl
      _ < n * (3 * weight (n%27)) := Nat.mul_lt_mul_of_pos_left hw (by omega)
      _ = 3 * (n * weight (n%27)) := by ac_rfl

private theorem from26_aux (v n : ℕ) (hv : (n+1).factorization 2 = v) (hr : n%27=26) :
    ∃ t : ℕ, shortcut^[t] n%27=20 := by
  induction v using Nat.strong_induction_on generalizing n with
  | h v ih =>
    by_cases hp : n%2=0
    · have h13 : shortcut n%27=13 := by rw [evenTransition n hp,hr]; decide
      have h20 : shortcut (shortcut n)%27=20 := by
        by_cases hp2 : shortcut n%2=0
        · rw [evenTransition (shortcut n) hp2,h13]; decide
        · rw [oddTransition (shortcut n) hp2,h13]; decide
      exact ⟨2,by simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using h20⟩
    · have h26 : shortcut n%27=26 := by rw [oddTransition n hp,hr]; decide
      have hnumer : 2*(shortcut n+1)=3*(n+1) := by
        unfold shortcut
        rw [if_neg hp]
        omega
      have hval := congrArg (fun x : ℕ => x.factorization 2) hnumer
      rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) (by omega),
        Nat.factorization_mul (by decide : (3:ℕ)≠0) (by omega)] at hval
      have htwo : (2:ℕ).factorization 2=1 := by simp [Nat.prime_two.factorization]
      have hthree : (3:ℕ).factorization 2=0 := by simp [Nat.prime_three.factorization]
      simp only [Finsupp.add_apply, htwo, hthree, Nat.zero_add, hv] at hval
      have hdecrease : (shortcut n+1).factorization 2 < v := by omega
      obtain ⟨t, ht⟩ := ih _ hdecrease (shortcut n) rfl h26
      exact ⟨t+1,by simpa only [Function.iterate_succ_apply] using ht⟩

private theorem shortcutTarget (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, shortcut^[t] n=1 ∨ shortcut^[t] n%27=20 := by
  generalize hmeasure : n*weight (n%27)=measure
  induction measure using Nat.strong_induction_on generalizing n with
  | h measure ih =>
    by_cases hs : n≤2
    · have hval : n=1 ∨ n=2 := by omega
      rcases hval with rfl | rfl
      · exact ⟨0,Or.inl rfl⟩
      · exact ⟨1,Or.inl rfl⟩
    by_cases h20 : n%27=20
    · exact ⟨0,Or.inr h20⟩
    by_cases h26 : n%27=26
    · obtain ⟨t,ht⟩ := from26_aux ((n+1).factorization 2) n rfl h26
      exact ⟨t,Or.inr ht⟩
    by_cases hnext20 : shortcut n%27=20
    · exact ⟨1,Or.inr hnext20⟩
    by_cases hnext26 : shortcut n%27=26
    · obtain ⟨t,ht⟩ := from26_aux ((shortcut n+1).factorization 2) (shortcut n) rfl hnext26
      exact ⟨t+1,Or.inr (by simpa only [Function.iterate_succ_apply] using ht)⟩
    have hlt := weightStrictDrop n (by omega) h20 h26 hnext20 hnext26
    rw [hmeasure] at hlt
    obtain ⟨t,ht⟩ := ih _ hlt (shortcut n) (shortcutPos n hn) rfl
    exact ⟨t+1,by simpa only [Function.iterate_succ_apply] using ht⟩

private theorem shortcutStepOrdinary (n : ℕ) :
    ∃ k : ℕ, collatzStep^[k] n = shortcut n := by
  by_cases h : n%2=0
  · refine ⟨1, ?_⟩
    simp [shortcut, collatzStep, Nat.even_iff, h]
  · refine ⟨2, ?_⟩
    have he : (3*n+1)%2=0 := by omega
    rw [show (2:ℕ) = 1+1 by decide, Function.iterate_succ_apply, Function.iterate_one]
    simp [shortcut, collatzStep, Nat.even_iff, h, he]

private theorem shortcutIterOrdinary (t n : ℕ) :
    ∃ k : ℕ, collatzStep^[k] n = shortcut^[t] n := by
  induction t generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨a,ha⟩ := shortcutStepOrdinary n
    obtain ⟨b,hb⟩ := ih (shortcut n)
    refine ⟨b+a,?_⟩
    rw [Function.iterate_add_apply,ha,hb,Function.iterate_succ_apply]

theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, collatzStep^[t] n=1 ∨ collatzStep^[t] n%27=20 := by
  obtain ⟨t,ht⟩ := shortcutTarget n hn
  obtain ⟨k,hk⟩ := shortcutIterOrdinary t n
  exact ⟨k,hk.symm ▸ ht⟩
