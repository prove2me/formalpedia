-- Prove2me | solution 1 for GlobalTheory.Mem.R3.LedRec.exists_bare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T13:05:20.314779+00:00
-- url     : https://prove2.me/submissions/5d20ee51-5663-4cd7-aca2-fbb6381aee49

import Mathlib
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExplicitParameters
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
import Definitions.hex_d0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBare
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_6a.hex_9f.Thm_GlobalTheory_MemN_shaOK_shaTrue
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_48.hex_62.Thm_GlobalTheory_Mem_Top_exists_nStage_grpTrue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LedRec
namespace GlobalTheory.Mem.R3.LedRec
theorem _root_.solution (hG : GlobalTheory.Published.GreenCuspidal) {B : Base} {C : Cols B} (a : Late B C) (f : Fr B.toPre) (η : ℝ) :
    ∃ b : Late B C, GrpTrue b.N f ∧ b.V.div.etaF = η ∧ ∀ w j, b.D.what₂.Aj j w = 0 := by
  obtain ⟨N, -, -, hN, -⟩ := exists_nStage_grpTrue hG B C (bare a.W) (GlobalTheory.MemN.shaOK_shaTrue B.toPre) (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) f
  exact ⟨⟨bare a.W, { a.V with div := { a.V.div with etaF := η } }, { a.S with }, N, a.G⟩, hN, rfl, fun _ _ => rfl⟩
end GlobalTheory.Mem.R3.LedRec
