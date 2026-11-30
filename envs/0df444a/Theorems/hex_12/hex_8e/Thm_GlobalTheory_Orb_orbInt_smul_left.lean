-- Prove2me | Theorems.hex_12.hex_8e.Thm_GlobalTheory_Orb_orbInt_smul_left
-- name    : GlobalTheory.Orb.orbInt_smul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:28:07.5389+00:00
-- url     : https://prove2.me/theorems/128ebe6e-22fe-5124-9d5f-d8fd5edce464
-- title:
--   Orb: orb Int smul left
-- statement:
--   The Orb construction uses the orb Int smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L427-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L427-L429

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H : Type} [Group H]
variable [MeasurableSpace H]
variable {dh : Measure H} {γ : H} {dt : Measure (cent γ)} {f f' : H → ℂ} {c c' : ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H] [dh.IsHaarMeasure] [dt.IsHaarMeasure]
  [dt.IsMulRightInvariant]

theorem GlobalTheory.Orb.orbInt_smul_left (a : ℝ≥0) : orbInt (a • dh) γ dt f = a * orbInt dh γ dt f := by sorry
