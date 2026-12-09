-- Prove2me | solution 1 for Prove2MeSpiveyWar.three_standard_cycles
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T04:30:35.820087+00:00
-- url     : https://prove2.me/submissions/5e7030df-5eb9-463b-b14b-f0799364e035

import Mathlib
import Definitions.hex_f6.hex_e8.Def_Prove2MeSpiveyWar

open Prove2MeSpiveyWar

namespace SpiveyWarProof

/-- Walk the orbit once: every visited state is live and differs from `s0`,
and after `n` more steps the walk is back at `s0`. -/
def chk (p : Policy) (s0 : State) : ℕ → State → Bool
  | 0, s => decide (s = s0)
  | n+1, s => (live s && !decide (s = s0)) && chk p s0 n (step p s)

lemma run_succ (p : Policy) (k : ℕ) (s : State) : run p (k+1) s = run p k (step p s) := rfl

lemma chk_sound (p : Policy) (s0 : State) : ∀ (n : ℕ) (s : State), chk p s0 n s = true →
    (∀ k < n, live (run p k s) = true ∧ run p k s ≠ s0) ∧ run p n s = s0
  | 0, s, h => by
    simp only [chk, decide_eq_true_eq] at h
    exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), h⟩
  | n+1, s, h => by
    simp only [chk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨hl, hne⟩, hrest⟩ := h
    obtain ⟨h1, h2⟩ := chk_sound p s0 n (step p s) hrest
    refine ⟨fun k hk => ?_, by rw [run_succ]; exact h2⟩
    cases k with
    | zero => exact ⟨hl, hne⟩
    | succ k =>
      rw [run_succ]
      exact h1 k (by omega)

lemma run_add (p : Policy) : ∀ (a b : ℕ) (s : State), run p (a + b) s = run p a (run p b s)
  | _, 0, _ => rfl
  | a, b+1, s => by
    calc run p (a + (b+1)) s = run p (a + b) (step p s) := rfl
      _ = run p a (run p b (step p s)) := run_add p a b (step p s)
      _ = run p a (run p (b+1) s) := rfl

lemma liveCycle_of_chk (p : Policy) (s : State) (N : ℕ) (hN : 0 < N) (hstd : standard s)
    (hlive : live s = true) (hc : chk p s (N-1) (step p s) = true) : LiveCycle p s N := by
  obtain ⟨h1, h2⟩ := chk_sound p s (N-1) (step p s) hc
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N-1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2
  have hper : run p (M+1) s = s := by rw [run_succ]; exact h2
  have hlt : ∀ t, t < M + 1 → live (run p t s) = true := by
    intro t ht
    cases t with
    | zero => exact hlive
    | succ k => rw [run_succ]; exact (h1 k (by omega)).1
  refine ⟨hstd, hper, ?_, ?_⟩
  · intro t ht0 htN
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t-1, by omega⟩
    rw [run_succ]; exact (h1 k (by omega)).2
  · intro t
    have hq : ∀ q, run p (q * (M+1)) s = s := by
      intro q
      induction q with
      | zero => rw [Nat.zero_mul]; rfl
      | succ q ih => rw [Nat.succ_mul, run_add, hper, ih]
    have : run p t s = run p (t % (M+1)) s := by
      conv_lhs => rw [← Nat.mod_add_div' t (M+1)]
      rw [run_add, hq]
    rw [this]
    exact hlt _ (Nat.mod_lt _ (by omega))

end SpiveyWarProof

open Prove2MeSpiveyWar in
theorem solution :
    LiveCycle .rank rankDeal 90 ∧ LiveCycle .seat seatDeal 180 ∧
      LiveCycle .clockwise clockwiseDeal 19320 := by
  refine ⟨?_, ?_, ?_⟩
  · exact SpiveyWarProof.liveCycle_of_chk _ _ _ (by norm_num)
      (by dsimp only [standard]; decide) (by decide) (by decide +kernel)
  · exact SpiveyWarProof.liveCycle_of_chk _ _ _ (by norm_num)
      (by dsimp only [standard]; decide) (by decide) (by decide +kernel)
  · exact SpiveyWarProof.liveCycle_of_chk _ _ _ (by norm_num)
      (by dsimp only [standard]; decide) (by decide) (by decide +kernel)
