-- Prove2me | Theorems.hex_33.hex_2e.Thm_BookProof_FockStatistics_essentiallySelfAdjointOn_cfermionic_inc
-- name    : BookProof.FockStatistics.essentiallySelfAdjointOn_cfermionic_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-10T06:58:40.556761+00:00
-- url     : https://prove2.me/theorems/332e23df-5f9b-4ffe-8cef-cfdb3cd00750
-- title:
--   `BookProof.FockStatistics.essentiallySelfAdjointOn_cfermionic_inc` (n : ℕ) : EssentiallySelfAdjointOn (redDom (cfermionicProj Hs n) (fockSectorDom Hs D n)) (cfermionicSectorOp Hs D A n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockStatisticsCompletion`.
--
--   `BookProof.FockStatistics.essentiallySelfAdjointOn_cfermionic_inc` (n : ℕ) : EssentiallySelfAdjointOn (redDom (cfermionicProj Hs n) (fockSectorDom Hs D n)) (cfermionicSectorOp Hs D A n)
--
--   Formalization note: Lean 4 identifier `BookProof.FockStatistics.essentiallySelfAdjointOn_cfermionic_inc`.
--
--   Replaces the unuploadable node `BookProof_FockStatistics_essentiallySelfAdjointOn_cfermionic`, whose statement name is already declared inside its published definition bundle; the `_inc` suffix publishes the same statement as its own node.

-- Generated from ChapterFockStatisticsCompletion.lean — theorem BookProof.FockStatistics.essentiallySelfAdjointOn_cfermionic_inc
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Mathlib
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Definitions.hex_79.hex_42.Def_ChapterA
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_cd.hex_1e.Def_ChapterMaschkeFiniteGroup
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_82.hex_d7.Def_ChapterA1c
import Definitions.hex_cd.hex_1e.Def_ChapterMaschkeFiniteGroup
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
open BookProof.ChapterA
open BookProof.ChapterA.System
open BookProof.ChapterMaschkeFiniteGroup
open BookProof.TensorCore



open BookProof.ReducedEsa
open BookProof.FarisLavine
open BookProof.SecondQuantizationCore

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]
variable (Hs : IPSpace) (D : Submodule ℂ Hs.carrier) (A : D →ₗ[ℂ] Hs.carrier)
variable [CompleteSpace Hs.carrier] (hdense : Dense (D : Set Hs.carrier))
  (hsym : SymmetricOn D A) (hesa : EssentiallySelfAdjointOn D A)

include hdense hesa hsym in

theorem BookProof.FockStatistics.essentiallySelfAdjointOn_cfermionic_inc (n : ℕ) :
    EssentiallySelfAdjointOn (redDom (cfermionicProj Hs n) (fockSectorDom Hs D n))
      (cfermionicSectorOp Hs D A n) := by sorry
