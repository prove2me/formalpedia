-- Prove2me | solution 1 for Arxiv2507_18491.different_layers_direct_component
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:13:12.550488+00:00
-- url     : https://prove2.me/submissions/d1118524-0897-404b-86fa-c3cc8b77fbc7

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open MeasureTheory Filter Topology

namespace Sol_FMM_direct
open Arxiv2507_18491

lemma mono {L : ℕ} {d : ℕ → ℝ} (hd : IsInterfaces L d) {i j : ℕ} (hij : i ≤ j) (hj : j < L) :
    d j ≤ d i := by
  rcases hij.lt_or_eq with h | h
  · exact (hd i j h hj).le
  · rw [h]

lemma lt_abs_of {x y : ℝ} (h : x < y) : x < |y| := lt_of_lt_of_le h (le_abs_self y)

lemma lt_abs_of' {x y : ℝ} (h : x < -y) : x < |y| := lt_of_lt_of_le h (neg_le_abs y)

end Sol_FMM_direct

open Arxiv2507_18491 Sol_FMM_direct in
theorem solution (L : ℕ) (d : ℕ → ℝ) (hd : IsInterfaces L d)
    (l l' : ℕ) (hll : l ≠ l') (z z' : ℝ) (hz : InLayer L d l z) (hz' : InLayer L d l' z') :
    (l < l' → CompDefined L l l' true true ∧ vertDist d l l' true true z z' = |z - z'| ∧
      ∀ a b : Dir, CompDefined L l l' a b → ¬(a = true ∧ b = true) →
        |z - z'| < vertDist d l l' a b z z') ∧
    (l' < l → CompDefined L l l' false false ∧ vertDist d l l' false false z z' = |z - z'| ∧
      ∀ a b : Dir, CompDefined L l l' a b → ¬(a = false ∧ b = false) →
        |z - z'| < vertDist d l l' a b z z') := by
  obtain ⟨hlL, hz1, hz2⟩ := hz
  obtain ⟨hlL', hz1', hz2'⟩ := hz'
  constructor
  · intro h
    have h1 : d l < z := hz2.resolve_left (by omega)
    have h2 : z' < d (l' - 1) := hz1'.resolve_left (by omega)
    have h3 : d (l' - 1) ≤ d l := mono hd (by omega) (by omega)
    have hzz : |z - z'| = z - z' := abs_of_pos (by linarith)
    refine ⟨by simp [CompDefined, h], by simp [vertDist, effZ, polZ, h], ?_⟩
    intro a b hc hab
    rw [hzz]
    cases a <;> cases b <;> simp only [CompDefined] at hc <;>
      simp only [vertDist, effZ, polZ, Arxiv2507_18491.refl, h, h.le, if_true, if_false, Bool.false_eq_true] <;>
      simp at hab
    · -- false false
      have hc' : 1 ≤ l ∧ l' + 1 ≤ L := by omega
      have h4 : z < d (l - 1) := hz1.resolve_left (by omega)
      have h5 : d l' < z' := hz2'.resolve_left (by omega)
      exact lt_abs_of (by linarith)
    · -- false true
      have h4 : z < d (l - 1) := hz1.resolve_left (by omega)
      exact lt_abs_of (by linarith)
    · -- true false
      have h5 : d l' < z' := hz2'.resolve_left (by omega)
      exact lt_abs_of (by linarith)
  · intro h
    have h1 : z < d (l - 1) := hz1.resolve_left (by omega)
    have h2 : d l' < z' := hz2'.resolve_left (by omega)
    have h3 : d (l - 1) ≤ d l' := mono hd (by omega) (by omega)
    have hn1 : ¬ l < l' := by omega
    have hn2 : ¬ l ≤ l' := by omega
    have hzz : |z - z'| = z' - z := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    refine ⟨by simp [CompDefined, h], by simp [vertDist, effZ, polZ, hn2], ?_⟩
    intro a b hc hab
    rw [hzz]
    cases a <;> cases b <;> simp only [CompDefined] at hc <;>
      simp only [vertDist, effZ, polZ, Arxiv2507_18491.refl, hn1, hn2, if_true, if_false, Bool.false_eq_true] <;>
      simp at hab
    · -- false true
      have h4 : z' < d (l' - 1) := hz1'.resolve_left (by omega)
      exact lt_abs_of' (by linarith)
    · -- true false
      have h4 : d l < z := hz2.resolve_left (by omega)
      exact lt_abs_of' (by linarith)
    · -- true true
      have h4 : d l < z := hz2.resolve_left (by omega)
      have h5 : z' < d (l' - 1) := hz1'.resolve_left (by omega)
      exact lt_abs_of' (by linarith)
