-- Prove2me | solution 1 for GlobalTheory.T.exists_sizeData_parameterChoice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:44:22.804439+00:00
-- url     : https://prove2.me/submissions/b3716419-340d-46b0-bb0d-c5c4675209b3

import Mathlib
import Definitions.hex_2e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SizeParametersNonempty
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_51.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParametersParametersNonemptyStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_08.hex_70.Thm_GlobalTheory_HeightCounting_Up_SizePar_exists_params


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ hL : GlobalTheory.Published.LocalLanglandsGL, AtMem hL fun _ _ _ _ w Z _ _ _ _ _ _ => ∃ L : SizeData₂ (w.D Z), Nonempty (ParameterChoice' (w.D Z) L)) ∧ AllSt fun _ _ _ _ _ _ x => (∃ L : SizeData₂ (Dof x), Nonempty (ParameterChoice' (Dof x) L)) ∧ ∀ Lc : LocAll (lay0 (Dof x)), ∃ L : SizeData₂ (withLoc Lc), Nonempty (ParameterChoice' (withLoc Lc) L) := by
  first | exact @GlobalTheory.HeightCounting.Up.SizePar.exists_params | exact GlobalTheory.HeightCounting.Up.SizePar.exists_params | (intros; apply GlobalTheory.HeightCounting.Up.SizePar.exists_params <;> assumption)
end _root_.GlobalTheory.T
