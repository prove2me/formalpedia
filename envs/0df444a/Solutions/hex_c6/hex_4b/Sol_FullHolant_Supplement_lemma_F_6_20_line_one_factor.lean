-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_line_one_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:09:46.872188+00:00
-- url     : https://prove2.me/submissions/9c848551-dfa0-4761-8969-ad1dc5dcf6b2

import Mathlib

set_option autoImplicit false

open Finset

theorem solution {k : ℕ} (a b : Fin k → Bool → ℂ)
    (ha : ∀ u, ∃ β, a u β ≠ 0) (hb : ∀ u, ∃ β, b u β ≠ 0)
    (r t : Fin k) (hrt : r ≠ t)
    (hdr : a r false * b r true - a r true * b r false ≠ 0)
    (hdt : a t false * b t true - a t true * b t false ≠ 0)
    (s : ℂ) (hs : s ≠ 0) :
    ¬ ∃ c : Fin k → Bool → ℂ, ∀ x : Fin k → Bool,
      (∏ u, a u (x u)) - s * ∏ u, b u (x u) = ∏ u, c u (x u) := by
  classical
  rintro ⟨c, hc⟩
  -- products split off block r
  have split : ∀ (f : Fin k → Bool → ℂ) (x : Fin k → Bool) (β : Bool),
      ∏ u, f u (Function.update x r β u) = f r β * ∏ u ∈ univ.erase r, f u (x u) := by
    intro f x β
    rw [← mul_prod_erase univ _ (mem_univ r)]
    simp only [Function.update_self]
    congr 1
    apply prod_congr rfl
    intro u hu
    rw [Function.update_of_ne (ne_of_mem_erase hu)]
  set Ra : (Fin k → Bool) → ℂ := fun x => ∏ u ∈ univ.erase r, a u (x u) with hRa
  set Rb : (Fin k → Bool) → ℂ := fun x => ∏ u ∈ univ.erase r, b u (x u) with hRb
  -- flattening minors of a rank-one tensor vanish
  have hminor : ∀ x y : Fin k → Bool,
      (a r false * Ra x - s * (b r false * Rb x)) * (a r true * Ra y - s * (b r true * Rb y)) -
        (a r true * Ra x - s * (b r true * Rb x)) * (a r false * Ra y - s * (b r false * Rb y))
        = 0 := by
    intro x y
    have e := fun z β => hc (Function.update z r β)
    simp only [split] at e
    rw [e x false, e y true, e x true, e y false]
    ring
  -- the two cofactor tensors are not proportional
  obtain ⟨za, hza⟩ : ∃ za : Fin k → Bool, ∀ u, a u (za u) ≠ 0 :=
    ⟨fun u => Classical.choose (ha u), fun u => Classical.choose_spec (ha u)⟩
  obtain ⟨zb, hzb⟩ : ∃ zb : Fin k → Bool, ∀ u, b u (zb u) ≠ 0 :=
    ⟨fun u => Classical.choose (hb u), fun u => Classical.choose_spec (hb u)⟩
  have hnp : ∃ x y : Fin k → Bool, Ra x * Rb y - Ra y * Rb x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hRaza : Ra za ≠ 0 := prod_ne_zero_iff.mpr (fun u _ => hza u)
    have hRbzb : Rb zb ≠ 0 := prod_ne_zero_iff.mpr (fun u _ => hzb u)
    have h1 := hall za zb
    have hRbza : Rb za ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero] at h1
      exact mul_ne_zero hRaza hRbzb h1
    have hbza : ∀ u ∈ univ.erase r, b u (za u) ≠ 0 := prod_ne_zero_iff.mp hRbza
    have ht : t ∈ univ.erase r := mem_erase.mpr ⟨hrt.symm, mem_univ t⟩
    have split2 : ∀ (f : Fin k → Bool → ℂ) (β : Bool),
        ∏ u ∈ univ.erase r, f u (Function.update za t β u) =
          f t β * ∏ u ∈ (univ.erase r).erase t, f u (za u) := by
      intro f β
      rw [← mul_prod_erase _ _ ht]
      simp only [Function.update_self]
      congr 1
      apply prod_congr rfl
      intro u hu
      rw [Function.update_of_ne (ne_of_mem_erase hu)]
    have hA : ∏ u ∈ (univ.erase r).erase t, a u (za u) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun u _ => hza u)
    have hB : ∏ u ∈ (univ.erase r).erase t, b u (za u) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun u hu => hbza u (mem_of_mem_erase hu))
    have h2 := hall (Function.update za t false) (Function.update za t true)
    simp only [hRa, hRb, split2] at h2
    apply hdt
    have : (∏ u ∈ (univ.erase r).erase t, a u (za u)) * (∏ u ∈ (univ.erase r).erase t, b u (za u)) *
        (a t false * b t true - a t true * b t false) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero hA hB)
    · exact h
  obtain ⟨x, y, hxy⟩ := hnp
  have := hminor x y
  apply mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) hdr) hxy
  linear_combination this
