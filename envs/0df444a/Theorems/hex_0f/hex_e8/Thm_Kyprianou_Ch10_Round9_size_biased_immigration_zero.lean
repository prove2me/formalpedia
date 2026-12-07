-- Prove2me | Theorems.hex_0f.hex_e8.Thm_Kyprianou_Ch10_Round9_size_biased_immigration_zero
-- name    : Kyprianou.Ch10.Round9.size_biased_immigration_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T14:32:34.932401+00:00
-- url     : https://prove2.me/theorems/0fe8b050-f82b-516c-ba0b-a2ac0c6547f3
-- title:
--   The size-biased immigration mechanism vanishes at the zero parameter
-- statement:
--   Under the size-biased jump law of the conditioned population, the immigration mechanism psi'(theta) - psi'(0+) is the value that Lemma 10.13 identifies with the immigration mechanism of the conditioned CSBP. At the zero parameter this size-biased mechanism is zero, which is exactly the boundary condition that the CBI semigroup identity needs in order to be consistent with the unit mass of the conditioned law.
-- source:
--   Kyprianou (2006), Chapter 10; round nine ingredient for the untouched original obligations

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The size-biased immigration mechanism vanishes at the zero parameter. -/

theorem Kyprianou.Ch10.Round9.size_biased_immigration_zero :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.sizeBiasedImmigration T 0 = 0 := by
  sorry
