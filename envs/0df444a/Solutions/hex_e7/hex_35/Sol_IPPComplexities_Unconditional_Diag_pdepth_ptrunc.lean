-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.pdepth_ptrunc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:54:22.996745+00:00
-- url     : https://prove2.me/submissions/ea442949-8a1f-4192-b84e-cda54620db4b

import Definitions.hex_3a.hex_13.Def_IPPComplexities_Unconditional_DiagLaw
namespace IPPComplexities.Unconditional.Diag
namespace TruncAux
theorem bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]
end TruncAux
open TruncAux in
theorem play_trunc {n : ℕ} (x : Input n) (P : Prover) (s : Plan n) (t : List Bool) (d : ℕ)
    (h : ∀ o ∈ (play x P s t).support, o.queries + o.communication ≤ d) :
    play x P (ptrunc d s) t = play x P s t := by
  induction s generalizing t d with
  | halt b => cases d <;> rfl
  | query i l r ihl ihr =>
    cases d with
    | zero =>
      exfalso
      obtain ⟨o, ho⟩ := (play x P (.query i l r) t).support_nonempty
      have := h o ho
      simp only [play] at ho
      split_ifs at ho <;>
      · rw [PMF.mem_support_map_iff] at ho
        obtain ⟨a, _, rfl⟩ := ho
        simp [addQuery] at this
    | succ d =>
      simp only [ptrunc, play]
      split_ifs with hx
      · congr 1
        apply ihr
        intro o ho
        have := h (addQuery o) (by
          simp only [play, hx, if_true]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩)
        simp [addQuery] at this; omega
      · congr 1
        apply ihl
        intro o ho
        have := h (addQuery o) (by
          simp only [play, hx]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩)
        simp [addQuery] at this; omega
  | send b s ih =>
    cases d with
    | zero =>
      exfalso
      obtain ⟨o, ho⟩ := (play x P (.send b s) t).support_nonempty
      have := h o ho
      simp only [play] at ho
      rw [PMF.mem_support_map_iff] at ho
      obtain ⟨a, _, rfl⟩ := ho
      simp [addBit] at this
    | succ d =>
      simp only [ptrunc, play]
      congr 1
      apply ih
      intro o ho
      have := h (addBit o) (by
        simp only [play]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩)
      simp [addBit] at this; omega
  | receive l r ihl ihr =>
    cases d with
    | zero =>
      exfalso
      obtain ⟨o, ho⟩ := (play x P (.receive l r) t).support_nonempty
      have := h o ho
      simp only [play] at ho
      rw [PMF.mem_support_bind_iff] at ho
      obtain ⟨b, _, hb⟩ := ho
      cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hb <;>
      · rw [PMF.mem_support_map_iff] at hb
        obtain ⟨a, _, rfl⟩ := hb
        simp [addBit] at this
    | succ d =>
      simp only [ptrunc, play]
      apply bind_congr_supp
      intro b hb
      cases b
      · simp only [Bool.false_eq_true, if_false]
        congr 1
        apply ihl
        intro o ho
        have := h (addBit o) (by
          simp only [play]
          rw [PMF.mem_support_bind_iff]
          exact ⟨false, hb, by simp only [Bool.false_eq_true, if_false]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩⟩)
        simp [addBit] at this; omega
      · simp only [if_true]
        congr 1
        apply ihr
        intro o ho
        have := h (addBit o) (by
          simp only [play]
          rw [PMF.mem_support_bind_iff]
          exact ⟨true, hb, by simp only [if_true]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩⟩)
        simp [addBit] at this; omega
theorem _root_.solution {n : ℕ} (d : ℕ) (s : Plan n) : pdepth (ptrunc d s) ≤ d := by
  induction s generalizing d with
  | halt b => cases d <;> simp [ptrunc, pdepth]
  | query i l r ihl ihr =>
    cases d with
    | zero => simp [ptrunc, pdepth]
    | succ d => simp only [ptrunc, pdepth]; have := ihl d; have := ihr d; omega
  | send b s ih =>
    cases d with
    | zero => simp [ptrunc, pdepth]
    | succ d => simp only [ptrunc, pdepth]; have := ih d; omega
  | receive l r ihl ihr =>
    cases d with
    | zero => simp [ptrunc, pdepth]
    | succ d => simp only [ptrunc, pdepth]; have := ihl d; have := ihr d; omega
end IPPComplexities.Unconditional.Diag
