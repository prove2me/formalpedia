-- Prove2me | solution 1 for FanoChain.exact_minimum_marks
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-29T12:26:23.921261+00:00
-- url     : https://prove2.me/submissions/b56fe9a3-1692-4a8f-a8de-5ed66a794075

import Definitions.hex_1f.hex_2f.Def_FanoChainMarking

open FanoChain

private theorem moves : ∀ m : Mask,
    ((step 1 m = 1 ∧ 6 ≤ marks m) ∨ (step 1 m = 5 ∧ 4 ≤ marks m) ∨ step 1 m = 7) ∧
    ((step 5 m = 5 ∧ 6 ≤ marks m) ∨ step 5 m = 7) ∧ step 7 m = 7 := by decide +kernel

private theorem ends : ∀ (m : Mask) (e : Bool),
    (blocked 1 [] m e = true → 6 ≤ cost [] m e) ∧
    (blocked 5 [] m e = true → 6 ≤ cost [] m e) ∧
    blocked 7 [] m e = false := by decide +kernel

private theorem bounds (ms : List Mask) (z : Mask) (e : Bool) :
    (blocked 1 ms z e = true → 6 * ms.length + 4 ≤ cost ms z e) ∧
    (blocked 5 ms z e = true → 6 * ms.length + 6 ≤ cost ms z e) ∧
    blocked 7 ms z e = false := by
  induction ms with
  | nil =>
    obtain ⟨ha,hc,hf⟩ := ends z e
    exact ⟨fun h => Nat.le_trans (by decide : 4 ≤ 6) (ha h), hc, hf⟩
  | cons m ms ih =>
    obtain ⟨ha,hc,hf⟩ := ih
    obtain ⟨ma,mc,mf⟩ := moves m
    simp only [blocked, cost, List.length_cons]
    refine ⟨?_, ?_, by rw [mf]; exact hf⟩
    · intro h
      rcases ma with ⟨hstep,hcost⟩ | ⟨hstep,hcost⟩ | hstep
      · rw [hstep] at h; have := ha h; omega
      · rw [hstep] at h; have := hc h; omega
      · rw [hstep, hf] at h; contradiction
    · intro h
      rcases mc with ⟨hstep,hcost⟩ | hstep
      · rw [hstep] at h; have := hc h; omega
      · rw [hstep, hf] at h; contradiction

private theorem witnessTail (n : Nat) :
    blocked 5 (List.replicate n 63) 59 true = true ∧
    cost (List.replicate n 63) 59 true = 6*n+6 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hs : step 5 63 = 5 := by decide
    have hc : marks 63 = 6 := by decide
    rw [List.replicate_succ]
    exact ⟨by simpa only [blocked, hs] using ih.1, by
      simp only [cost, hc, ih.2]; omega⟩

theorem solution (n : Nat) : FanoChain.Minimum n (if n = 0 then 6 else 6*n+4) := by
  cases n with
  | zero =>
    refine ⟨⟨[], 63, false, rfl, by decide, by decide⟩, ?_⟩
    rintro d ⟨l, z, e, hl, hb, hc⟩
    cases l with
    | nil => exact hc ▸ (ends z e).1 hb
    | cons m ms => simp at hl
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine ⟨⟨30 :: List.replicate n 63, 59, true, by simp, ?_, ?_⟩, ?_⟩
    · change blocked (step 1 30) (List.replicate n 63) 59 true = true
      exact (witnessTail n).1
    · have hc : marks 30 = 4 := by decide
      simp only [cost, hc, (witnessTail n).2]; omega
    · rintro d ⟨l,z,e,hl,hb,hc⟩
      have h := (bounds l z e).1 hb
      simpa only [hl, hc] using h
