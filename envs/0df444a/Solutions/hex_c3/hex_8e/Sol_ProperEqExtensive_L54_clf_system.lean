-- Prove2me | solution 1 for ProperEqExtensive.L54.clf_system
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:15:33.848458+00:00
-- url     : https://prove2.me/submissions/0658c113-31d3-45b9-9043-ba51873a843f

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L54

open ProperEqExtensive

lemma clf_row (h a : ℝ) : max h 0 * a ≤ 0 ↔ (0 < h → a ≤ 0) := by
  constructor
  · intro H hh
    rw [max_eq_left hh.le] at H
    by_contra ha; push_neg at ha
    have := mul_pos hh ha; linarith
  · intro H
    rcases le_or_gt h 0 with hh | hh
    · rw [max_eq_right hh, zero_mul]
    · rw [max_eq_left hh.le]; exact mul_nonpos_of_nonneg_of_nonpos hh.le (H hh)

lemma le_one_of_mem (T : TFDP) {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (σ : Fin T.m) : x σ ≤ 1 := by
  have key : ∀ n, ∀ τ, T.depth τ ≤ n → x τ ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro τ hτ
      match h : T.dec τ with
      | none => rw [(T.dec_eq_none_iff τ).1 h, hx.1]
      | some j => have := T.depth_lt τ j h; omega
    | succ n ih =>
      intro τ hτ
      match h : T.dec τ with
      | none => rw [(T.dec_eq_none_iff τ).1 h, hx.1]
      | some j =>
        have hlt := T.depth_lt τ j h
        have hp := ih (T.parent j) (by omega)
        have hmem : τ ∈ T.acts j := by simp [TFDP.acts, h]
        have : x τ ≤ x (T.parent j) := by
          rw [hx.2.1 j]
          exact Finset.single_le_sum (fun i _ => hx.2.2 i) hmem
        linarith
  exact key _ σ le_rfl

theorem clf_system' (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ) :
    ((∀ σ, x σ ∈ Set.Icc (-1 : ℝ) 1) ∧ x ∈ T.seqPoly ∧ (∀ σ, (ε / 2) ^ T.m ≤ x σ) ∧
      ∀ σ σ', max (T.ustar u σ' - T.ustar u σ) 0 * (x σ - ε * x σ') ≤ 0) ↔
    T.IsSeqProperBRFloor u ε x := by
  have key : ∀ σ σ', max (T.ustar u σ' - T.ustar u σ) 0 * (x σ - ε * x σ') ≤ 0 ↔
      (T.ustar u σ < T.ustar u σ' → x σ ≤ ε * x σ') := by
    intro σ σ'
    rw [clf_row, sub_pos, sub_nonpos]
  unfold TFDP.IsSeqProperBRFloor
  simp only [key]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hx, hf, hc⟩
    refine ⟨fun σ => ⟨?_, le_one_of_mem T hx σ⟩, hx, hf, hc⟩
    have := hx.2.2 σ
    linarith

end ProperEqExtensive.L54

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ) :
    ((∀ σ, x σ ∈ Set.Icc (-1 : ℝ) 1) ∧ x ∈ T.seqPoly ∧ (∀ σ, (ε / 2) ^ T.m ≤ x σ) ∧
      ∀ σ σ', max (T.ustar u σ' - T.ustar u σ) 0 * (x σ - ε * x σ') ≤ 0) ↔
    T.IsSeqProperBRFloor u ε x :=
  ProperEqExtensive.L54.clf_system' T u ε x
