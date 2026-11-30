-- Prove2me | Theorems.hex_48.hex_01.Thm_BookProof_FockStatistics_cfermionicProj_sectorEmb_inc
-- name    : BookProof.FockStatistics.cfermionicProj_sectorEmb_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-10T06:57:44.73733+00:00
-- url     : https://prove2.me/theorems/48019101-5251-4030-a322-29bb2c5e521d
-- title:
--   `BookProof.FockStatistics.cfermionicProj_sectorEmb_inc` (n : ℕ) (x : (Hs.pow n).carrier) : cfermionicProj Hs n (sectorEmb Hs n x) = sectorEmb Hs n (fermionicProj Hs n x)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockStatisticsCompletion`.
--
--   `BookProof.FockStatistics.cfermionicProj_sectorEmb_inc` (n : ℕ) (x : (Hs.pow n).carrier) : cfermionicProj Hs n (sectorEmb Hs n x) = sectorEmb Hs n (fermionicProj Hs n x)
--
--   Formalization note: Lean 4 identifier `BookProof.FockStatistics.cfermionicProj_sectorEmb_inc`.
--
--   Replaces the unuploadable node `BookProof_FockStatistics_cfermionicProj_sectorEmb`, whose statement name is already declared inside its published definition bundle; the `_inc` suffix publishes the same statement as its own node.

-- Generated from ChapterFockStatisticsCompletion.lean — theorem BookProof.FockStatistics.cfermionicProj_sectorEmb_inc
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Mathlib
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_cd.hex_1e.Def_ChapterMaschkeFiniteGroup
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_cd.hex_1e.Def_ChapterMaschkeFiniteGroup
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_35.hex_54.Def_ChapterWignerOrbitClassification
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.ChapterMaschkeFiniteGroup
open BookProof.TensorCore
open BookProof.ChapterWignerLittleGroup



open BookProof.ReducedEsa
open BookProof.SecondQuantizationCore
open BookProof.PermSector

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]
variable (Hs : IPSpace) (D : Submodule ℂ Hs.carrier) (A : D →ₗ[ℂ] Hs.carrier)

theorem BookProof.FockStatistics.cfermionicProj_sectorEmb_inc (n : ℕ) (x : (Hs.pow n).carrier) :
    cfermionicProj Hs n (sectorEmb Hs n x) = sectorEmb Hs n (fermionicProj Hs n x) := by sorry
