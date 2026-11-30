-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.core_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:12:42.63829+00:00
-- url     : https://prove2.me/submissions/de5983e5-9921-42c3-804e-833e82086c90

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost
import Theorems.hex_5b.hex_c9.Thm_AnonymousDirectedCounting_Exact_core_test_correct
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact
namespace CoreUpper
open scoped Classical
theorem inboxAt_replicate (t : ℕ) (k : ℕ) (h : History t) :
    inboxAt t (Multiset.replicate k (⟨t, h⟩ : VistaState)) = Multiset.replicate k h := by
  induction k with
  | zero => simp [inboxAt]
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.replicate_succ]
    unfold inboxAt at ih ⊢
    rw [Multiset.filterMap_cons_some _ _ _ (b := h) (by simp), ih]
theorem inboxAt_sum {m : ℕ} (t : ℕ) (s : Finset (Fin m)) (k : Fin m → ℕ) (h : Fin m → History t) :
    inboxAt t (∑ y ∈ s, Multiset.replicate (k y) (⟨t, h y⟩ : VistaState)) =
      ∑ y ∈ s, Multiset.replicate (k y) (h y) := by
  induction s using Finset.induction_on with
  | empty => simp [inboxAt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← inboxAt_replicate t (k a) (h a)]
    unfold inboxAt
    rw [Multiset.filterMap_add]
variable {n : ℕ} (G : NetworkModel n)
theorem exec_active : ∀ t : ℕ, (∀ r < t, ∀ y, (execution coreProtocol G r y).2 = none) →
    ∀ x, execution coreProtocol G t x =
      (⟨t, history G t x⟩, if t = 0 then none else coreOutput ⟨t, history G t x⟩ G.leaders.card) := by
  intro t
  induction t with
  | zero => intro _ x; rfl
  | succ t ih =>
    intro hnone x
    have hold : ∀ y, execution coreProtocol G t y =
        (⟨t, history G t y⟩, if t = 0 then none else
          coreOutput ⟨t, history G t y⟩ G.leaders.card) :=
      ih (fun r hr y => hnone r (by omega) y)
    have hnt : ∀ y, (execution coreProtocol G t y).2 = none := fun y => hnone t (by omega) y
    have hrec : received G (t + 1) (execution coreProtocol G t) x =
        ∑ y : Fin n, Multiset.replicate (G.arcs (t + 1) y x) (⟨t, history G t y⟩ : VistaState) := by
      unfold received
      apply Finset.sum_congr rfl
      intro y _
      rw [hnt y, hold y]
      simp
    show (if (execution coreProtocol G t x).2.isSome then execution coreProtocol G t x else
      (coreProtocol.update G.leaders.card (execution coreProtocol G t x).1
        (received G (t + 1) (execution coreProtocol G t) x) (outdegree G (t + 1) x),
       coreProtocol.output (coreProtocol.update G.leaders.card (execution coreProtocol G t x).1
        (received G (t + 1) (execution coreProtocol G t) x) (outdegree G (t + 1) x))
        G.leaders.card)) = _
    rw [hnt x]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    rw [hrec, hold x]
    have hupd : coreProtocol.update G.leaders.card (⟨t, history G t x⟩ : VistaState)
        (∑ y : Fin n, Multiset.replicate (G.arcs (t + 1) y x) (⟨t, history G t y⟩ : VistaState))
        (outdegree G (t + 1) x) = ⟨t + 1, history G (t + 1) x⟩ := by
      show vistaUpdate _ _ _ = _
      unfold vistaUpdate
      simp only
      rw [inboxAt_sum t Finset.univ (fun y => G.arcs (t + 1) y x) (fun y => history G t y)]
      rfl
    rw [hupd]
    simp
    rfl
theorem leaders_pos (hG : Admissible G) : 1 ≤ G.leaders.card :=
  Finset.card_pos.mpr hG.2.1
theorem leaders_le (hG : Admissible G) : G.leaders.card ≤ n := by
  simpa using Finset.card_le_univ G.leaders
theorem key (hG : Admissible G) (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ 2 * n - 1) (x : Fin n) :
    coreOutput ⟨t, history G t x⟩ G.leaders.card =
      if t = 2 * n - 1 then some n else none := by
  have h1 := leaders_pos G hG
  have h2 := leaders_le G hG
  have hct := core_test_correct G hG x
  unfold coreOutput
  simp only
  by_cases htT : t = 2 * n - 1
  · rw [if_pos htT, if_pos]
    · congr 1; omega
    · refine ⟨by omega, by omega, ?_⟩
      have e1 : (t + 1) / 2 = n := by omega
      rw [e1, htT]
      exact hct.2
  · rw [if_neg htT, if_neg]
    rintro ⟨hodd, hm, hacc⟩
    have hm' : (t + 1) / 2 < n := by omega
    apply hct.1 ((t + 1) / 2) hm hm'
    have e : 2 * ((t + 1) / 2) - 1 = t := by omega
    rw [e]
    exact hacc
theorem upper (hG : Admissible G) :
    SimultaneousCountingAt coreProtocol G (2 * n - 1) := by
  have h1 := leaders_pos G hG
  have h2 := leaders_le G hG
  set T := 2 * n - 1 with hTdef
  have hT1 : 1 ≤ T := by omega
  have hall : ∀ t, t ≤ T → ∀ x, execution coreProtocol G t x =
      (⟨t, history G t x⟩, if t = 0 then none else
        coreOutput ⟨t, history G t x⟩ G.leaders.card) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htT
      apply exec_active
      intro r hr y
      rw [ih r hr (by omega) y]
      by_cases hr0 : r = 0
      · simp [hr0]
      · simp only [hr0, if_false]
        rw [key G hG r (by omega) (by omega) y, if_neg (by omega)]
  refine ⟨hT1, fun x => ⟨fun r hr => ?_, ?_⟩⟩
  · rw [hall r (by omega) x]
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, if_false]
      rw [key G hG r (by omega) (by omega) x, if_neg (by omega)]
  · rw [hall T le_rfl x]
    simp only [show T ≠ 0 by omega, if_false]
    rw [key G hG T hT1 le_rfl x, if_pos rfl]
end CoreUpper
end AnonymousDirectedCounting.Exact
open AnonymousDirectedCounting.Exact in
theorem solution :
    ∀ (n : ℕ) (G : NetworkModel n), Admissible G →
      SimultaneousCountingAt coreProtocol G (2 * n - 1) :=
  fun _ G hG => CoreUpper.upper G hG
