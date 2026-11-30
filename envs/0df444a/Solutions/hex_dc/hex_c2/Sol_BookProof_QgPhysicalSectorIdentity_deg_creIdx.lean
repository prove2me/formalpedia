-- Prove2me | solution 1 for BookProof.QgPhysicalSectorIdentity.deg_creIdx
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T04:11:20.294223+00:00
-- url     : https://prove2.me/submissions/20e118c3-8b5e-4779-8057-950e183bf681

import Definitions.hex_7d.hex_ed.Def_ChapterGaugeFixing
import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Mathlib
import Definitions.hex_26.hex_16.Def_ChapterQgPhysicalSectorIdentity
-- Generated from ChapterQgPhysicalSectorIdentity.lean — theorem BookProof.QgPhysicalSectorIdentity.deg_creIdx
open BookProof.QgPhysicalSectorIdentity



open BookProof.GaugeFixing
open BookProof.FockQuadratic
open BookProof.OperatorSeries
open BookProof.FarisLavine
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LpNat
open BookProof.NavierStokesFlow.IkebeKato
open scoped ENNReal

variable {F : BiDegree → Type} (S : DerivativeVariableFixingSystem F)
variable {ι : Type*}


theorem solution (i : ι) : deg (creIdx i) = 1 := by
  simp [deg, creIdx, Finsupp.sum_single_index]

