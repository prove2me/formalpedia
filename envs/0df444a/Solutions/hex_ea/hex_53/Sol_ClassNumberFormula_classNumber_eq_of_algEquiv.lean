-- Prove2me | solution 1 for ClassNumberFormula.classNumber_eq_of_algEquiv
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:37:14.332377+00:00
-- url     : https://prove2.me/submissions/33c921ce-1b92-40eb-8dc7-ce5bad74d612

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (K K' : Type*) [Field K] [NumberField K]
    [Field K'] [NumberField K'] (e : K ≃ₐ[ℚ] K') :
    NumberField.classNumber K = NumberField.classNumber K' := by
  unfold NumberField.classNumber
  exact Fintype.card_congr
    (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv)).toEquiv
