-- Prove2me | Theorems.hex_00.hex_c1.Thm_BookProof_QgPhysicalSectorIdentity_lagrange_term_zero_of_fixing
-- name    : BookProof.QgPhysicalSectorIdentity.lagrange_term_zero_of_fixing
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:32:36.391879+00:00
-- url     : https://prove2.me/theorems/00c16019-898f-434f-885c-db41e25d1de6
-- title:
--   `BookProof.QgPhysicalSectorIdentity.lagrange_term_zero_of_fixing` (hfix : gaugeField S.toGaugeFixingSystem = S.toGaugeFixingSystem.zero (1, 0)) : S.mul (1, 0) (1, 0) S.B (gaugeFiel
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgPhysicalSectorIdentity`.
--
--   `BookProof.QgPhysicalSectorIdentity.lagrange_term_zero_of_fixing` (hfix : gaugeField S.toGaugeFixingSystem = S.toGaugeFixingSystem.zero (1, 0)) : S.mul (1, 0) (1, 0) S.B (gaugeField S.toGaugeFixingSystem) = S.zero (2, 0)
--
--   Formalization note: Lean 4 identifier `BookProof.QgPhysicalSectorIdentity.lagrange_term_zero_of_fixing`.

-- Generated from ChapterQgPhysicalSectorIdentity.lean — theorem BookProof.QgPhysicalSectorIdentity.lagrange_term_zero_of_fixing
import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Mathlib
import Definitions.hex_26.hex_16.Def_ChapterQgPhysicalSectorIdentity
import Definitions.hex_7d.hex_ed.Def_ChapterGaugeFixing
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
open BookProof.GaugeFixing
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.QgPhysicalSectorIdentity



open BookProof.GaugeFixing
open BookProof.FockQuadratic
open BookProof.OperatorSeries
open BookProof.FarisLavine
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LpNat
open BookProof.NavierStokesFlow.IkebeKato
open scoped ENNReal

variable {F : BiDegree → Type} (S : DerivativeVariableFixingSystem F)

theorem BookProof.QgPhysicalSectorIdentity.lagrange_term_zero_of_fixing
    (hfix : gaugeField S.toGaugeFixingSystem = S.toGaugeFixingSystem.zero (1, 0)) :
    S.mul (1, 0) (1, 0) S.B (gaugeField S.toGaugeFixingSystem) = S.zero (2, 0) := by sorry
