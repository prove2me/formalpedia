-- Prove2me | Theorems.hex_41.hex_e9.Thm_GlobalTheory_StdFrameObj_diagSpaces_coordPre
-- name    : GlobalTheory.StdFrameObj.diagSpaces_coordPre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:16:19.37703+00:00
-- url     : https://prove2.me/theorems/41e9f135-692a-531a-8ad0-0d9d5cec3e49
-- title:
--   Std Frame Obj: diag Spaces coord Pre
-- statement:
--   The Std Frame Obj construction uses the diag Spaces coord Pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardFrameOfDiagonalStages.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardFrameOfDiagonalStages.lean#L31-L32

import Mathlib
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesNorm
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdFrameObj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.IndefR Formalism.IndefR.FWT GlobalTheory.Mem
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.StdFrameObj.diagSpaces_coordPre (P : PreCh) (L : LevCh P) : DiagSpaces (coordPre P L).sp := by sorry
