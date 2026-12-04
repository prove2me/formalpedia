-- Prove2me | Theorems.hex_13.hex_a7.Thm_GlobalTheory_AdSpan_ReVec_ThetaCarry_reW_map_fin
-- name    : GlobalTheory.AdSpan.ReVec.ThetaCarry.reW_map_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:46:11.62565+00:00
-- url     : https://prove2.me/theorems/13a7862a-01ff-5a77-bca9-ccad36d2e7ff
-- title:
--   Theta Carry: re W map fin
-- statement:
--   The Theta Carry construction uses the re W map fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSmoothThetaFunctionReframeFunctionOnHoms.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSmoothThetaFunctionReframeFunctionOnHoms.lean#L36-L40

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapAFrPMulFrPinv
import Definitions.hex_85.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothThetaFunctionReframeFunctionOnHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open GlobalTheory.AdSpan.ReVec
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.ReVec GlobalTheory.AdSpan.ReVec.ThetaCarry

theorem GlobalTheory.AdSpan.ReVec.ThetaCarry.reW_map_fin {D : D7} (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) {u : WO (reS S b) T}
    (hu : u.map (finPart D) = 0) : (reW S T b u).map (finPart D) = 0 := by sorry
