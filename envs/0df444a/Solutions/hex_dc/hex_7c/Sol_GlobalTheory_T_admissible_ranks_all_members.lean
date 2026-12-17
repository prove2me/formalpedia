-- Prove2me | solution 1 for GlobalTheory.T.admissible_ranks_all_members
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:41:26.625899+00:00
-- url     : https://prove2.me/submissions/6ae6fd90-5727-4711-b9f8-fd6b1f2d9c57

import Mathlib
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembers
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_a8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembersStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_MemberRanks_admissible_ranks_at_member


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (p : Bl.Prm hL), GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (Bl.IsLinked p) (fun _ D _ _ _ => Formalism.MainNotions.LocalBesselAndTopKernel.FamilyMidVolume D) := by
  first | exact @GlobalTheory.MemberRanks.admissible_ranks_at_member | exact GlobalTheory.MemberRanks.admissible_ranks_at_member | (intros; apply GlobalTheory.MemberRanks.admissible_ranks_at_member <;> assumption)
end _root_.GlobalTheory.T
