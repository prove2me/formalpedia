-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.infinite_scattering
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:59:18.070052+00:00
-- url     : https://prove2.me/submissions/02313a4b-0dc3-440c-a26f-dba93562711f

import Theorems.hex_60.hex_19.Thm_EnumeratingComplexity224_Dichotomy_stage_step
import Theorems.hex_e1.hex_44.Thm_EnumeratingComplexity224_Dichotomy_process_elementary
import Theorems.hex_d7.hex_37.Thm_EnumeratingComplexity224_Dichotomy_stageOutput_congr

open EnumeratingComplexity224.Dichotomy

namespace EC224C

theorem step_printed (m : Machine) (p y : Word) (w : Tape) (s : Configuration) :
    s.printed ⊆ (machineStep m p y w s).printed := by
  unfold machineStep
  split
  · exact subset_rfl
  · rename_i instr _
    generalize (Nat.unpair instr).1 = tag
    rcases tag with _ | _ | _ | _ | _ | tag <;> simp [Finset.subset_insert]

theorem stageOutput_mono (m : Machine) (p y : Word) (w : Tape) :
    Monotone (stageOutput m p y w) := by
  apply monotone_nat_of_le_succ
  intro t
  exact step_printed m p y w _

theorem words_length : ∀ (j : ℕ) (x : Word), x ∈ words j → x.length = j
  | 0, x, h => by simp [words] at h; simp [h]
  | j + 1, x, h => by
    simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨u, hu, hx | hx⟩ := h <;> simp [hx, words_length j u hu]

theorem fast_eq (p : Machine) (t : ℕ) (w : Tape) :
    fastPosition p t (tapePrefix w t) = stageOutput p [] [] w t := by
  unfold fastPosition
  apply stageOutput_congr
  intro i hi
  simp [extend, tapePrefix, hi]

theorem rel_step (m p : Machine) (k l t : ℕ) (w : Tape)
    (h : released (slowState m p k l (t + 1) w) = true) :
    (frozen (slowState m p k l t w) &&
        (catPositions m l (t + 1)).contains (position (slowState m p k l t w))) = true ∧
      fastPosition p (t + 1) (tapePrefix w (t + 1)) ⊆ position (slowState m p k l (t + 1) w) := by
  have hs := (stage_step m p k l w).2 t
  dsimp only at hs
  by_cases hc : (frozen (slowState m p k l t w) &&
        (catPositions m l (t + 1)).contains (position (slowState m p k l t w))) = true
  · refine ⟨hc, ?_⟩
    rw [if_pos hc] at hs
    rcases hs with hs | ⟨_, _, _, _, hsub, _⟩
    · rw [hs]; exact subset_rfl
    · exact hsub
  · exfalso
    rw [if_neg hc] at hs
    rcases hs with hs | ⟨_, _, hr, _⟩
    · rw [hs] at h; simp [released] at h
    · rw [hr] at h; simp [released] at h

end EC224C

open EC224C in
theorem solution (m p : Machine)
    (hm : OptimalDeterministic m) (hp : OptimalRandom p)
    (k l : ℕ) (S : Set ℕ) (hS : S.Infinite)
    (hR : ENNReal.ofReal (dyadic k) ≤ probability p S [])
    (hA : ∃ w : Tape, enumerated p [] [] w = S ∧ caseA m p k l w) :
    complexity m S ≤ (l : ℕ∞) := by
  classical
  obtain ⟨w, hw, hA⟩ := hA
  have hSmem : ∀ n, n ∈ S ↔ ∃ t, n ∈ stageOutput p [] [] w t := by
    intro n; rw [← hw]; rfl
  have hpe := process_elementary m p
  have hposS : ∀ t, ↑(position (slowState m p k l t w)) ⊆ S := by
    intro t n hn
    exact (hSmem n).2 ⟨t, hpe.1 k l t w hn⟩
  have hmono : Monotone (fun t => position (slowState m p k l t w)) := hpe.2.1 k l w
  set Ps : List Word := (List.range (l + 1)).flatMap words with hPs
  have hrel0 : released (slowState m p k l 0 w) = false := by
    rw [(stage_step m p k l w).1]; rfl
  -- pigeonhole
  have key : ∃ q ∈ Ps, ∀ T, ∃ t ≥ T, released (slowState m p k l (t + 1) w) = true ∧
      stageOutput m q [] (fun _ => false) (t + 1) = position (slowState m p k l t w) := by
    by_contra hne
    push Not at hne
    have hne' : ∀ q, ∃ T, q ∈ Ps → ∀ t ≥ T, released (slowState m p k l (t + 1) w) = true →
        stageOutput m q [] (fun _ => false) (t + 1) ≠ position (slowState m p k l t w) := by
      intro q
      by_cases hq : q ∈ Ps
      · obtain ⟨T, hT⟩ := hne q hq
        exact ⟨T, fun _ => hT⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose Tf hTf using hne'
    obtain ⟨t, ht, hrel⟩ := hA ((Ps.map Tf).sum + 1)
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hc := (rel_step m p k l t' w hrel).1
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    obtain ⟨_, hc⟩ := hc
    unfold catPositions at hc
    rw [List.mem_map] at hc
    obtain ⟨q, hq, hqe⟩ := hc
    have hle : Tf q ≤ (Ps.map Tf).sum := List.le_sum_of_mem (List.mem_map_of_mem hq)
    exact hTf q hq t' (by omega) hrel hqe
  obtain ⟨q, hq, hqT⟩ := key
  have hqlen : q.length ≤ l := by
    rw [hPs, List.mem_flatMap] at hq
    obtain ⟨j, hj, hqj⟩ := hq
    rw [words_length j q hqj]
    simp at hj; omega
  have hCmono := stageOutput_mono m q [] (fun _ => false)
  have hdet : deterministicOutput m q = S := by
    ext n
    show (∃ t, n ∈ stageOutput m q [] (fun _ => false) t) ↔ n ∈ S
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨t', ht', _, he⟩ := hqT t
      have : n ∈ stageOutput m q [] (fun _ => false) (t' + 1) := hCmono (by omega) ht
      rw [he] at this
      exact hposS t' this
    · intro hn
      obtain ⟨t1, ht1⟩ := (hSmem n).1 hn
      obtain ⟨t, ht, hrel, _⟩ := hqT t1
      have hfast := (rel_step m p k l t w hrel).2
      rw [fast_eq] at hfast
      have hn1 : n ∈ position (slowState m p k l (t + 1) w) :=
        hfast (stageOutput_mono p [] [] w (by omega) ht1)
      obtain ⟨t', ht', _, he⟩ := hqT (t + 1)
      refine ⟨t' + 1, ?_⟩
      rw [he]
      exact hmono ht' hn1
  calc complexity m S ≤ (q.length : ℕ∞) := by
        unfold complexity
        exact sInf_le ⟨q, hdet, rfl⟩
    _ ≤ (l : ℕ∞) := by exact_mod_cast hqlen
