-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.comp_one
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:34:37.382155+00:00
-- url     : https://prove2.me/submissions/013579c9-5474-4343-a9ea-847e3b3327e6

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (f : BinaryQuadForm) : f.comp 1 = f := by
  ext <;> simp [BinaryQuadForm.comp]
