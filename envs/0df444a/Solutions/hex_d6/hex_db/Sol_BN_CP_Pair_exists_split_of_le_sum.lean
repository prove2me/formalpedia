-- Prove2me | solution 1 for BN.CP.Pair.exists_split_of_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:54:21.474008+00:00
-- url     : https://prove2.me/submissions/35b0e1e4-a99b-40a6-9cda-de33ebcb447a

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {q : ℕ} (bound : Fin q → ℝ) (h : ℝ)
    (h0 : 0 ≤ h) (hb : ∀ a, 0 ≤ bound a) (hle : h ≤ ∑ a, bound a) :
    ∃ alloc : Fin q → ℝ,
      (∀ a, 0 ≤ alloc a) ∧ (∀ a, alloc a ≤ bound a) ∧ ∑ a, alloc a = h := by
  induction q generalizing h with
  | zero =>
    refine ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a, ?_⟩
    simp at hle ⊢
    linarith
  | succ q ih =>
    set b0 := bound 0
    set h0' := min h b0
    set h' := h - h0'
    have hh' : 0 ≤ h' := sub_nonneg.mpr (min_le_left _ _)
    have hle' : h' ≤ ∑ a : Fin q, bound a.succ := by
      rw [Fin.sum_univ_succ] at hle
      rcases le_total h b0 with hle0 | hge0
      · simp [h', h0', min_eq_left hle0]
        exact Finset.sum_nonneg fun a _ => hb a.succ
      · simp [h', h0', min_eq_right hge0]
        linarith
    obtain ⟨alloc', hnn, hbd, hsum⟩ :=
      ih (fun a => bound a.succ) h' hh' (fun a => hb a.succ) hle'
    refine ⟨Fin.cons h0' alloc', ?_, ?_, ?_⟩
    · intro a
      induction a using Fin.cases with
      | zero =>
        change 0 ≤ min h (bound 0)
        exact le_min_iff.2 ⟨h0, hb 0⟩
      | succ a => simpa using hnn a
    · intro a
      induction a using Fin.cases with
      | zero =>
        change min h (bound 0) ≤ bound 0
        exact min_le_right _ _
      | succ a => simpa using hbd a
    · rw [Fin.sum_univ_succ]
      simp [hsum, h']
end BN
