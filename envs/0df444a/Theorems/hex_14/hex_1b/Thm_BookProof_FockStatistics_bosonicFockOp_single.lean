-- Prove2me | Theorems.hex_14.hex_1b.Thm_BookProof_FockStatistics_bosonicFockOp_single
-- name    : BookProof.FockStatistics.bosonicFockOp_single
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-10T14:29:05.725653+00:00
-- url     : https://prove2.me/theorems/141b40d6-d1df-4335-a012-5165379c7767
-- title:
--   `BookProof.FockStatistics.bosonicFockOp_single` (n : ℕ) (u : redDom (bosonicProj Hs n) (sectorDom Hs D n)) : (bosonicFockOp Hs D A ⟨lp.single 2 n ((u : sector (bosonicProj Hs n))),
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockStatisticsEsa`.
--
--   `BookProof.FockStatistics.bosonicFockOp_single` (n : ℕ) (u : redDom (bosonicProj Hs n) (sectorDom Hs D n)) : (bosonicFockOp Hs D A ⟨lp.single 2 n ((u : sector (bosonicProj Hs n))), single_mem_dsCore (D := fun n : ℕ => redDom (bosonicProj Hs n) (sectorDom Hs D n)) n u⟩ : bosonicFock Hs) = lp.single 2 n (bosonicSectorOp Hs D A n u)
--
--   Formalization note: Lean 4 identifier `BookProof.FockStatistics.bosonicFockOp_single`.

-- Generated from ChapterFockStatisticsEsa.lean — theorem BookProof.FockStatistics.bosonicFockOp_single
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_c4.hex_0f.Def_ChapterEsaOneParticleDGamma
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_d9.hex_28.Def_ChapterFockStatisticsEsa
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
import Theorems.hex_62.hex_25.Thm_BookProof_DirectSumEsa_single_mem_dsCore
open BookProof.TensorCore



open scoped TensorProduct ENNReal
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.TensorPerm BookProof.PermSector
open BookProof.SecondQuantizationCore BookProof.DirectSumEsa

noncomputable section

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {Hs : IPSpace} [CompleteSpace Hs.carrier] {D : Submodule ℂ Hs.carrier}
  (A : D →ₗ[ℂ] Hs.carrier) (hdense : Dense (D : Set Hs.carrier)) (hsym : SymmetricOn D A)
  (hesa : EssentiallySelfAdjointOn D A)
variable (D₀ : Submodule ℂ Hs.carrier)

theorem BookProof.FockStatistics.bosonicFockOp_single (n : ℕ)
    (u : redDom (bosonicProj Hs n) (sectorDom Hs D n)) :
    (bosonicFockOp Hs D A ⟨lp.single 2 n ((u : sector (bosonicProj Hs n))),
        single_mem_dsCore (D := fun n : ℕ => redDom (bosonicProj Hs n) (sectorDom Hs D n))
          n u⟩ : bosonicFock Hs)
      = lp.single 2 n (bosonicSectorOp Hs D A n u) := by sorry
