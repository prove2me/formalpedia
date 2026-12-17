-- Prove2me | Theorems.hex_22.hex_8d.Thm_GlobalTheory_Core_HypAt_hypL_at_points
-- name    : GlobalTheory.Core.HypAt.hypL_at_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:26:44.382569+00:00
-- url     : https://prove2.me/theorems/228d3e70-5960-529a-87c6-e3f57ac022e1
-- title:
--   Hyp At: hyp L at points
-- statement:
--   The Hyp At construction uses the hyp L at points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DegreeHypothesisAllMembers.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DegreeHypothesisAllMembers.lean#L89-L92

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobalRowsOfSizeParameters
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NodesOfSizeData
import Definitions.hex_c2.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypothesesOfGlobalRowsAndNodesStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EventuallyConstructedPointHostSizeNumerical
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceLowerBoundAllMembersStatement
import Definitions.hex_72.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceUpperBoundAllMembersStatement
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DegreeHypothesisAllMembers
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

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
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.HypAt

theorem GlobalTheory.Core.HypAt.hypL_at_points : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (p : Bl.Prm hL) (A B : Formalism.MainNotions.Inhab.FC → ℝ), GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (Bl.IsLinked p) (fun κ D O _ _ => GlobalTheory.Core.Deg.HypL D O.L.sc.L (max (A κ.C) (8 * κ.C.CGam)) (max (B κ.C) 40) (κ.C.P.CYL + 1) (1 / 4) 3 (1 / 2) κ.C.CTu) := by sorry
