-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:12.081049+00:00
-- url     : https://prove2.me/submissions/65cc0673-ef06-45fc-848a-1d0fc286a064

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem FGAux.reflY_fx (s : Sq) (x y : ℝ) : s.reflY.fx x y = s.fx x (1 - y) := by
  simp only [Sq.fx, Sq.reflY, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.reflY_fy (s : Sq) (x y : ℝ) : s.reflY.fy x y = -s.fy x (1 - y) := by
  simp only [Sq.fy, Sq.reflY, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.swap_fx (s : Sq) (x y : ℝ) : s.swap.fx x y = s.fy y x := by
  simp only [Sq.fx, Sq.fy, Sq.swap, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.swap_fy (s : Sq) (x y : ℝ) : s.swap.fy x y = s.fx y x := by
  simp only [Sq.fx, Sq.fy, Sq.swap, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.neg_fx (s : Sq) (x y : ℝ) : s.neg.fx x y = -s.fx x y := by
  simp only [Sq.fx, Sq.neg, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem FGAux.neg_fy (s : Sq) (x y : ℝ) : s.neg.fy x y = -s.fy x y := by
  simp only [Sq.fy, Sq.neg, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring

theorem solution (s : Sq) (h : s.Good) : s.reflY.Good ∧ s.swap.Good ∧ s.neg.Good := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx0 hx1 hy0 hy1
    rw [FGAux.reflY_fx, FGAux.reflY_fy, abs_neg]
    exact h x (1 - y) hx0 hx1 (by linarith) (by linarith)
  · intro x y hx0 hx1 hy0 hy1
    rw [FGAux.swap_fx, FGAux.swap_fy]
    exact (h y x hy0 hy1 hx0 hx1).symm
  · intro x y hx0 hx1 hy0 hy1
    rw [FGAux.neg_fx, FGAux.neg_fy, abs_neg, abs_neg]
    exact h x y hx0 hx1 hy0 hy1
