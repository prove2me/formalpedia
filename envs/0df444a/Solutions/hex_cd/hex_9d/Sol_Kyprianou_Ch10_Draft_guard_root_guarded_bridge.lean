-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_root_guarded_bridge
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T04:24:08.190968+00:00
-- url     : https://prove2.me/submissions/bb51569d-ceb2-46c4-a76e-c9e040958154

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ (psi : Kyprianou.Ch10.Progeny.Time → ℝ),
      Kyprianou.Ch10.Progeny.rightmostRootGuarded psi =
          Kyprianou.Ch10.Progeny.rightmostRoot psi ∨
      Kyprianou.Ch10.Progeny.rightmostRootGuarded psi =
          (⊤ : Kyprianou.Ch10.Progeny.Mass) := by
  intro psi
  classical
  by_cases h : Set.Nonempty {q : Kyprianou.Ch10.Progeny.Time | psi q = 0}
  · left
    unfold Kyprianou.Ch10.Progeny.rightmostRootGuarded
    unfold Kyprianou.Ch10.Progeny.rightmostRoot
    rw [dif_pos h]
  · right
    unfold Kyprianou.Ch10.Progeny.rightmostRootGuarded
    rw [dif_neg h]
