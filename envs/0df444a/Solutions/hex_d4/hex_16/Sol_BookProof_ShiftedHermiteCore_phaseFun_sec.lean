-- Prove2me | solution 1 for BookProof.ShiftedHermiteCore.phaseFun_sec
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-18T09:34:20.408635+00:00
-- url     : https://prove2.me/submissions/c3ce2f29-d86a-497d-a2a4-e93a9fe08da9

-- Generated from ChapterShiftedHermiteCore.lean — solution of BookProof.ShiftedHermiteCore.phaseFun_sec
import Mathlib
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
import Theorems.hex_ac.hex_f0.Thm_BookProof_ShiftedHermiteCore_phaseArg_sec
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
open BookProof.ShiftedHermiteCore











open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic

noncomputable section

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (k x : Vd d) (i : Fin d) (t : ℝ) :
    phaseFun k (sec i x t)
      = phaseFun k x * Complex.exp (Complex.I * (((k i * (t - x i) : ℝ)) : ℂ)) := by

  rw [phaseFun, phaseFun, phaseArg_sec, ← Complex.exp_add]
  congr 1
  push_cast
  ring
