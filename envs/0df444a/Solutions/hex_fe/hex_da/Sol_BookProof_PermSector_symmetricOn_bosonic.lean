-- Prove2me | solution 1 for BookProof.PermSector.symmetricOn_bosonic
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-09T18:17:20.023595+00:00
-- url     : https://prove2.me/submissions/7d53697c-e7ce-4c36-b4a0-c306f64b6cb2

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.symmetricOn_bosonic
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_5e.hex_40.Thm_BookProof_PermSector_isReducingProjection_bosonicProj
import Theorems.hex_52.hex_a8.Thm_BookProof_PermSector_permRep_mem_sectorDom
import Theorems.hex_e6.hex_61.Thm_BookProof_PermSector_permRep_commutes_sectorDom
import Theorems.hex_b9.hex_0f.Thm_BookProof_GroupAverage_UnitaryRep_avgProj_mem
import Theorems.hex_c7.hex_e0.Thm_BookProof_GroupAverage_UnitaryRep_commutes_avgProj
import Theorems.hex_f5.hex_f4.Thm_BookProof_ReducedEsa_symmetricOn_redOp
import Theorems.hex_89.hex_13.Thm_BookProof_TensorCore_symmetricOn_sectorOp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.PermSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm
open BookProof.TensorCore

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (hA : SymmetricOn D₂ A) :
    SymmetricOn (redDom (bosonicProj Hs n) (sectorDom Hs D₂ n))
      (redOp (sectorOp Hs D₂ A n) (isReducingProjection_bosonicProj Hs n)
        ((permRep Hs n).commutes_avgProj
          (hD := permRep_mem_sectorDom Hs D₂ n)
          (permRep_commutes_sectorDom Hs D₂ A n))) := symmetricOn_redOp _ _ (symmetricOn_sectorOp Hs D₂ A hA n)
