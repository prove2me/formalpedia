-- Prove2me | solution 1 for BookProof.ChapterPvmFibreInducedSystem.homEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-16T20:57:01.655019+00:00
-- url     : https://prove2.me/submissions/f6bc50d6-3501-44a1-9cb1-6790b8f5d76c

-- Generated from ChapterPvmFibreInducedSystem.lean — solution of BookProof.ChapterPvmFibreInducedSystem.homEmb_apply
import Mathlib
import Definitions.hex_d7.hex_74.Def_ChapterPvmFibreInducedSystem
import Definitions.hex_3b.hex_43.Def_ChapterPvmMeasure
import Definitions.hex_a4.hex_4c.Def_ChapterPvmCyclicUnitary
import Definitions.hex_ce.hex_d6.Def_ChapterPvmCyclicDecomposition
import Definitions.hex_8a.hex_df.Def_ChapterPvmInducedSystem
import Definitions.hex_64.hex_10.Def_ChapterMackeyQuasiInvariant
import Definitions.hex_79.hex_b1.Def_ChapterL2FibreSum
import Definitions.hex_c6.hex_94.Def_ChapterHilbertSumIntertwine
open BookProof.ChapterPvmFibreInducedSystem



open MeasureTheory
open scoped InnerProductSpace


open BookProof.ChapterPvmMeasure BookProof.ChapterPvmCyclicUnitary
open BookProof.ChapterPvmCyclicDecomposition BookProof.ChapterPvmInducedSystem
open BookProof.ChapterMackeyQuasiInvariant BookProof.ChapterL2FibreSum
open BookProof.ChapterHilbertSumIntertwine

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : Pvm X H} {S : Set H} {μ : Measure X}

set_option maxHeartbeats 1000000 in
theorem solution (hmu : ∀ ψ : S, pvmMeasure P (ψ : H) = μ) (ψ : S) (f : Lp ℂ 2 μ) :
    homEmb hmu ψ f = swIsom P (ψ : H) ((lpCongr (hmu ψ)).symm f) := rfl
