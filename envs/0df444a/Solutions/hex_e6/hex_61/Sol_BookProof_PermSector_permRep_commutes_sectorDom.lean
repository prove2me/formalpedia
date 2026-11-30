-- Prove2me | solution 1 for BookProof.PermSector.permRep_commutes_sectorDom
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T20:19:10.062023+00:00
-- url     : https://prove2.me/submissions/c1180a5e-6951-4bb5-a57f-ac2dbf45f698

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.permRep_commutes_sectorDom
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_93.hex_10.Thm_BookProof_PermSector_sectorOp_permOp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
import Theorems.hex_52.hex_a8.Thm_BookProof_PermSector_permRep_mem_sectorDom
open BookProof.PermSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm
open BookProof.TensorCore
open BookProof.ChapterWignerLittleGroup

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : sectorDom Hs D₂ n) :
    sectorOp Hs D₂ A n ⟨(permRep Hs n).act σ (x : (Hs.pow n).carrier),
        permRep_mem_sectorDom Hs D₂ n σ _ x.2⟩
      = (permRep Hs n).act σ (sectorOp Hs D₂ A n x) := sectorOp_permOp Hs D₂ A n σ⁻¹ x
