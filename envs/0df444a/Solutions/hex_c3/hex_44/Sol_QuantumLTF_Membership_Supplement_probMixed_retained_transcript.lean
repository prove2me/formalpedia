-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.probMixed_retained_transcript
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-05T21:25:58.510876+00:00
-- url     : https://prove2.me/submissions/c6df4cf2-d59d-442a-93a4-0258b267ea90

import Mathlib
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
import Theorems.hex_74.hex_b2.Thm_QuantumLTF_Membership_Supplement_probMixed_ignore_spectator

set_option autoImplicit false
open QuantumLTF.Membership.Supplement
open Classical in
theorem solution
    {T A J : Type} [Fintype T] [Fintype A] [Fintype J]
    (decode : T → A) (ρ : Matrix T T ℂ) (η : Matrix J J ℂ)
    (V : Matrix (A × J) (A × J) ℂ) (E : A × J → Prop) :
    let lifted : Matrix (T × (A × J)) (T × (A × J)) ℂ := fun i j =>
      if i.1 = j.1 then V i.2 j.2 else 0
    let retained : Matrix (T × (A × J)) (T × (A × J)) ℂ := fun i j =>
      if i.2.1 = decode i.1 ∧ j.2.1 = decode j.1 then ρ i.1 j.1 * η i.2.2 j.2.2 else 0
    let reduced : Matrix (A × J) (A × J) ℂ := fun i j =>
      (if i.1 = j.1 then ∑ t : T, if i.1 = decode t then ρ t t else 0 else 0) * η i.2 j.2
    probMixed lifted retained (fun z => E z.2) = probMixed V reduced E := by
  classical
  intro lifted retained reduced
  let σ : Matrix (A × J) (A × J) ℂ := fun i j => ∑ t : T, retained (t,i) (t,j)
  have he : σ = reduced := by
    funext i j
    change (∑ t : T, if i.1 = decode t ∧ j.1 = decode t then ρ t t * η i.2 j.2 else 0) =
      (if i.1 = j.1 then ∑ t : T, if i.1 = decode t then ρ t t else 0 else 0) * η i.2 j.2
    by_cases h : i.1 = j.1
    · rw [if_pos h, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : i.1 = decode t
      · simp [← h, ht]
      · simp [ht]
    · rw [if_neg h, zero_mul]
      apply Finset.sum_eq_zero
      intro t _
      exact if_neg (fun h' => h (h'.1.trans h'.2.symm))
  calc
    _ = probMixed V σ E := probMixed_ignore_spectator V retained E
    _ = _ := by rw [he]
