-- Prove2me | solution 1 for LangtonsAnt.insertion
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:16.51309+00:00
-- url     : https://prove2.me/submissions/dc1c252e-8e05-403f-ba10-85bc010c505d

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_42.hex_31.Thm_LangtonsAnt_crossing_backward
import Theorems.hex_88.hex_3a.Thm_LangtonsAnt_crossing_forward
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_2a.hex_36.Thm_LangtonsAnt_run_stretchN_high
import Theorems.hex_ea.hex_1a.Thm_LangtonsAnt_run_stretchN_low
import Theorems.hex_70.hex_d3.Thm_LangtonsAnt_stretchN_seam

open LangtonsAnt in
theorem solution {L : Leveling} {P : Nat} (hP : 0 < P) (n : Nat) {σ : State} {s : Int}
    {τ : State} {s' : Int} {m : Nat} (h : Guarded L P σ s τ s' m) :
    ∃ k, run k σ = τ ∧ run (k + P * n * m) (stretchN L s n σ) = stretchN L s' n τ := by
  induction h with
  | start => exact ⟨0, rfl, rfl⟩
  | @low τ s' m _ h1 h2 ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k + 1, ?_, ?_⟩
    · rw [run_add, e1]; rfl
    · have e : k + 1 + P * n * m = (k + P * n * m) + 1 := by omega
      rw [e, run_add, e2]
      exact run_stretchN_low L s' 1 n τ
        (fun i hi => by have e0 : i = 0 := by omega
                        rw [e0]; exact h1) h2
  | @high τ s' m _ h1 h2 ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k + 1, ?_, ?_⟩
    · rw [run_add, e1]; rfl
    · have e : k + 1 + P * n * m = (k + P * n * m) + 1 := by omega
      rw [e, run_add, e2]
      exact run_stretchN_high L s' 1 n τ
        (fun i hi => by
          by_cases e0 : i = 0
          · rw [e0]; exact h1
          · have e1' : i = 1 := by omega
            rw [e1']; exact h2)
  | @seamUp τ s' s'' m _ hs hper hant ih =>
    obtain ⟨k, e1, e2⟩ := ih
    exact ⟨k, e1, by rw [e2, stretchN_seam L s' s'' hs n τ hper hant]⟩
  | @seamDown τ s' s'' m _ hs hper hant ih =>
    obtain ⟨k, e1, e2⟩ := ih
    exact ⟨k, e1, by rw [e2, ← stretchN_seam L s'' s' hs n τ hper hant]⟩
  | @forward τ s' s'' m _ hc ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    have e : k + P * n * (m + 1) = (k + P * n * m) + P * n := by rw [Nat.mul_succ, Nat.add_assoc]
    rw [e, run_add, e2]
    exact crossing_forward hP n τ s'' s' hc
  | @backward τ s' s'' m _ hc ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    have e : k + P * n * (m + 1) = (k + P * n * m) + P * n := by rw [Nat.mul_succ, Nat.add_assoc]
    rw [e, run_add, e2]
    exact crossing_backward hP n τ s' s'' hc
