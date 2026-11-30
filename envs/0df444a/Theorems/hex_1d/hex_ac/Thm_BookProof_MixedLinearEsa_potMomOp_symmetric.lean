-- Prove2me | Theorems.hex_1d.hex_ac.Thm_BookProof_MixedLinearEsa_potMomOp_symmetric
-- name    : BookProof.MixedLinearEsa.potMomOp_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T13:07:10.955297+00:00
-- url     : https://prove2.me/theorems/1daca117-8227-48a8-9822-3b63f2c61705
-- title:
--   `BookProof.MixedLinearEsa.potMomOp_symmetric` (W : V → ℝ) (hW : Function.HasTemperateGrowth W) (m : V) : SymmetricOn (schwartzDomain V) (opL2 (potMomOp W m))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterMixedLinearEsa`.
--
--   `BookProof.MixedLinearEsa.potMomOp_symmetric` (W : V → ℝ) (hW : Function.HasTemperateGrowth W) (m : V) : SymmetricOn (schwartzDomain V) (opL2 (potMomOp W m))
--
--   Formalization note: Lean 4 identifier `BookProof.MixedLinearEsa.potMomOp_symmetric`.

-- Generated from ChapterMixedLinearEsa.lean — theorem BookProof.MixedLinearEsa.potMomOp_symmetric
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_05.hex_65.Def_ChapterWaveUnboundedPotential
open BookProof.FourierMultiplierEsa
open BookProof.StrichartzWave
open BookProof.MixedLinearEsa



open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa BookProof.FarisLavine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem BookProof.MixedLinearEsa.potMomOp_symmetric (W : V → ℝ) (hW : Function.HasTemperateGrowth W) (m : V) :
    SymmetricOn (schwartzDomain V) (opL2 (potMomOp W m)) := by sorry
