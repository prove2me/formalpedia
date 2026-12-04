-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Model.baseLevel_eq_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:41:46.045315+00:00
-- url     : https://prove2.me/submissions/f2c2e2a5-43dd-4f09-8b31-61e8da4162bc

import Mathlib
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemLevelOfLocalDepth
import Theorems.hex_36.hex_ba.Thm_GlobalTheory_Mem_R3_Model_mem_level_of_local_depth
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Model
variable {B : Base} {px : PreX B.toPre} (I : ColIn B px)
namespace GlobalTheory.Mem.R3.Model
theorem _root_.solution : lev0 I = (Formalism.L2.Col.rP0 (R := B.R) I.Ch).grp := by
  ext g
  rw [mem_level_of_local_depth]
  refine ⟨fun h w _ => ⟨fun i j hij => unip_lower (h w) ?_, fun i _ => unip_diag (h w) i⟩, fun h w =>
    ⟨fun i j hij => (h w (Set.mem_univ _)).1 ?_, fun i => (h w (Set.mem_univ _)).2 i i.2⟩⟩
  · exact (Formalism.L2.Col.fine_lt_right i.2).1 hij
  · exact (Formalism.L2.Col.fine_lt_right i.2).2 hij
end GlobalTheory.Mem.R3.Model
