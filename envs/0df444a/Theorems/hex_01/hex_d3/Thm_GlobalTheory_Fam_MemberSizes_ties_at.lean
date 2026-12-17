-- Prove2me | Theorems.hex_01.hex_d3.Thm_GlobalTheory_Fam_MemberSizes_ties_at
-- name    : GlobalTheory.Fam.MemberSizes.ties_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:05:38.837578+00:00
-- url     : https://prove2.me/theorems/01d3a747-6a79-52f6-b04c-0eef6088b70e
-- title:
--   Member Sizes: ties at
-- statement:
--   The Member Sizes construction uses the ties at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConstantsExistForBundle.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConstantsExistForBundle.lean#L19-L20

import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_a8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembersStatement
import Definitions.hex_58.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DegreeHypothesisAllMembersStatement
import Definitions.hex_f2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataNonvanishingAllMembersStatement
import Definitions.hex_11.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeFrameAllMembersStatement
import Definitions.hex_f1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RankConditionAllMembersStatement
import Definitions.hex_50.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LargeGapAllMembersStatement
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConstantsExistForBundle
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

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
noncomputable section
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.MemberSizes
variable (hL : GlobalTheory.Published.LocalLanglandsGL) (p : Bl.Prm hL)

theorem GlobalTheory.Fam.MemberSizes.ties_at : GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (Bl.IsLinked p) (fun _ D _ _ _ => Formalism.BasicNotions.Ties D) := by sorry
