-- Prove2me | solution 1 for BookProof.TwoParticleSector.symmetricOn_bosonic
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-24T06:49:19.790335+00:00
-- url     : https://prove2.me/submissions/307b45df-9e66-45ad-a0c8-a03d769424ad

-- Generated from ChapterTwoParticleSectorEsa.lean — solution of BookProof.TwoParticleSector.symmetricOn_bosonic
import Mathlib
import Definitions.hex_23.hex_5f.Def_ChapterTwoParticleSectorEsa
import Theorems.hex_3f.hex_8c.Thm_BookProof_TwoParticleSector_swapH_mem_sectorDom
import Theorems.hex_c7.hex_c8.Thm_BookProof_TwoParticleSector_sectorOp_swapH
import Theorems.hex_18.hex_9f.Thm_BookProof_TwoParticleSector_isReducingProjection_bosonicProj
import Theorems.hex_0b.hex_15.Thm_BookProof_ReducedEsa_commutes_symProj
import Theorems.hex_21.hex_29.Thm_BookProof_ReducedEsa_symProj_mem
import Theorems.hex_f5.hex_f4.Thm_BookProof_ReducedEsa_symmetricOn_redOp
import Theorems.hex_89.hex_13.Thm_BookProof_TensorCore_symmetricOn_sectorOp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.TwoParticleSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.TensorCore

noncomputable section

variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {X}
variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier)
variable (A : D₂ →ₗ[ℂ] Hs.carrier)
variable (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (hA : SymmetricOn D₂ A) :
    @SymmetricOn ↥(sector (bosonicProj Hs)) _ _
      (redDom (bosonicProj Hs) (sectorDom Hs D₂ 2))
      (redOp (sectorOp Hs D₂ A 2) (isReducingProjection_bosonicProj Hs)
        (commutes_symProj (T := sectorOp Hs D₂ A 2)
          (hUD := fun _ hx => swapH_mem_sectorDom Hs D₂ hx) (sectorOp_swapH Hs D₂ A))) := symmetricOn_redOp _ _ (symmetricOn_sectorOp Hs D₂ A hA 2)
