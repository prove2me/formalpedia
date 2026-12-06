-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.guard_root_guarded_empty
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T04:29:11.655637+00:00
-- url     : https://prove2.me/submissions/65dc9423-e3ef-4b30-b5ff-11fec4676925

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ (psi : Kyprianou.Ch10.Progeny.Time → ℝ),
      ({q : Kyprianou.Ch10.Progeny.Time | psi q = 0} = ∅) →
      Kyprianou.Ch10.Progeny.rightmostRootGuarded psi = (⊤ : Kyprianou.Ch10.Progeny.Mass) := by
  intro psi h
  classical
  have hne : ¬ Set.Nonempty {q : Kyprianou.Ch10.Progeny.Time | psi q = 0} := by
    intro hn
    rcases hn with ⟨q, hq⟩
    rw [h] at hq
    exact absurd hq (by simp)
  unfold Kyprianou.Ch10.Progeny.rightmostRootGuarded
  rw [dif_neg hne]
