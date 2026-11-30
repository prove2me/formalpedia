-- Prove2me | solution 1 for BookProof.FockStatistics.hbosonicFock_symmetricOn_inc
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-10T09:46:27.813009+00:00
-- url     : https://prove2.me/submissions/2cd9dc4f-c1a5-426f-a415-e8bf87d1cdff

-- Generated from ChapterFockStatisticsCompletion.lean — solution of BookProof.FockStatistics.hbosonicFock_symmetricOn_inc
import Mathlib
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Theorems.hex_a1.hex_b3.Thm_BookProof_FockStatistics_symmetricOn_cbosonic_inc
import Theorems.hex_87.hex_ea.Thm_BookProof_DirectSumEsa_dsOp_symmetricOn
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
open BookProof.GroupAverage.UnitaryRep
open BookProof.FockStatistics




open BookProof.GroupAverage BookProof.ReducedEsa
open BookProof.TensorCore
open BookProof.FarisLavine
open BookProof.DirectSumEsa

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]
variable (Hs : IPSpace) (D : Submodule ℂ Hs.carrier) (A : D →ₗ[ℂ] Hs.carrier)
variable [CompleteSpace Hs.carrier] (hdense : Dense (D : Set Hs.carrier))
  (hsym : SymmetricOn D A) (hesa : EssentiallySelfAdjointOn D A)

set_option maxHeartbeats 1000000 in
include hsym in
theorem solution :
    SymmetricOn (hbosonicFockDom Hs D) (hbosonicFockOp Hs D A) := dsOp_symmetricOn _ (fun n => symmetricOn_cbosonic A hsym n)
