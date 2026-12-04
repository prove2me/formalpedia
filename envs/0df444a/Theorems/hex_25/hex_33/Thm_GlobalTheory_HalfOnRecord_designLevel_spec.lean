-- Prove2me | Theorems.hex_25.hex_33.Thm_GlobalTheory_HalfOnRecord_designLevel_spec
-- name    : GlobalTheory.HalfOnRecord.designLevel_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:19:06.799833+00:00
-- url     : https://prove2.me/theorems/25332d38-04a7-591f-94b3-a0633ac1b681
-- title:
--   Half On Record: design Level spec
-- statement:
--   The Half On Record construction uses the design Level spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankOneBaseWeightEqCmTheta.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankOneBaseWeightEqCmTheta.lean#L21-L22

import Mathlib
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankOneBaseWeightEqCmTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HalfOnRecord
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Pj.LPb Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Lev
  Formalism.IndefR.FWT GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign GlobalTheory.HalfCompare GlobalTheory.CoverHalf
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Level)
open Formalism.L2.Host (PiBar)
variable {D : D7}

theorem GlobalTheory.HalfOnRecord.designLevel_spec (P : PiBar D.host) :
    (designLevel P).M = D.host.g 0 * D.host.g 1 ∧ (designLevel P).A = 1 := by sorry
