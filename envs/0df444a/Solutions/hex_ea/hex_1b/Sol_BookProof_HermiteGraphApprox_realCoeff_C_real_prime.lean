-- Prove2me | solution 1 for BookProof.HermiteGraphApprox.realCoeff_C_real_prime
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T21:07:36.563898+00:00
-- url     : https://prove2.me/submissions/35c9873b-8589-4fe9-8e4c-3d4be617f5fd

-- Generated from ChapterHermiteGraphApprox.lean — solution of BookProof.HermiteGraphApprox.realCoeff_C_real'
import Mathlib
import Definitions.hex_41.hex_a8.Def_ChapterHermiteGraphApprox
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Definitions.hex_21.hex_7e.Def_ChapterDegKatoEsa
import Definitions.hex_89.hex_eb.Def_ChapterDegEnergyEstimate
import Definitions.hex_c5.hex_97.Def_ChapterHermiteLadderOrder
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.HermiteGraphApprox




open MeasureTheory SchwartzMap MvPolynomial Filter Topology
open BookProof.FarisLavine BookProof.StrichartzWave BookProof.ScalaronEsa
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgOneParticleCc BookProof.YangMillsHermite
open BookProof.DegSchrodinger BookProof.DegKatoEsa BookProof.DegEnergy BookProof.HermiteLadder
open BookProof.ConvolutionCalc
open scoped ENNReal
open BookProof.YangMillsHermite

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (c : ℝ) : RealCoeff (C ((c : ℝ) : ℂ) : MvPolynomial (Fin d) ℂ) := by

  change starP _ = _
  simp [starP]
