-- Prove2me | solution 1 for WilliamsonShmoys.disconnected_drawing_has_clear_connector__p2m_b040671a_9a8e_4ac4_8063_016043362478_a4
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:40:32.295929+00:00
-- url     : https://prove2.me/submissions/4f66b5ed-d09a-472d-aad1-f377ccafbcf1

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
open WilliamsonShmoys
set_option autoImplicit false

theorem solution :
    ¬ (∀ {V : Type} [Fintype V] [LinearOrder V]
      (H : SimpleGraph V) (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
      (hDisc : ¬ H.Connected),
      ∃ (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ) (u v : V) (c : ℝ → ℝ × ℝ),
      Function.Injective p ∧
      (∀ x y, x < y → H.Adj x y → ContinuousOn (arc x y) (Set.Icc 0 1) ∧
        Set.InjOn (arc x y) (Set.Icc 0 1) ∧ arc x y 0 = p x ∧ arc x y 1 = p y ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc x y t ≠ p w) ∧
      (∀ x y a b, x < y → a < b → H.Adj x y → H.Adj a b → (x, y) ≠ (a, b) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          arc x y t = arc a b s → (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1)) ∧
      u < v ∧ ¬ H.Adj u v ∧ ContinuousOn c (Set.Icc 0 1) ∧
      Set.InjOn c (Set.Icc 0 1) ∧ c 0 = p u ∧ c 1 = p v ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, c t ≠ p w) ∧
      (∀ x y, x < y → H.Adj x y → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ∀ s ∈ Set.Icc 0 1, c t ≠ arc x y s)) := by
  intro hclaim
  let H : SimpleGraph Empty := ⊥
  have hH : WilliamsonShmoys.HasPlanarDrawingOn H := by
    refine ⟨fun v => v.elim, fun u v t => u.elim, ?_, ?_, ?_⟩
    · intro x; exact x.elim
    · intro u; exact u.elim
    · intro u; exact u.elim
  have hDisc : ¬ H.Connected := by
    intro hc
    exact hc.nonempty.elim (fun x => x.elim)
  obtain ⟨p, arc, u, v, c, _⟩ := hclaim H hH hDisc
  exact u.elim
