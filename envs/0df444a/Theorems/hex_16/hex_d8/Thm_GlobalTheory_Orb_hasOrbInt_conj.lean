-- Prove2me | Theorems.hex_16.hex_d8.Thm_GlobalTheory_Orb_hasOrbInt_conj
-- name    : GlobalTheory.Orb.hasOrbInt_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:28:04.528293+00:00
-- url     : https://prove2.me/theorems/16d8a827-3c36-5af3-9fa0-565a9c64c2f3
-- title:
--   Orb: has Orb Int conj
-- statement:
--   The Orb construction uses the has Orb Int conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L456-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L456-L483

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

theorem GlobalTheory.Orb.hasOrbInt_conj [dh.IsMulRightInvariant] (g : H) {γ' : H} (h : g * γ * g⁻¹ = γ') (f : H → ℂ) (c : ℂ) :
    (HasOrbInt dh γ' (dt.map (centEquiv (conjEquiv g) γ h)) f c ↔ HasOrbInt dh γ dt f c) ∧
      orbInt dh γ' (dt.map (centEquiv (conjEquiv g) γ h)) f = orbInt dh γ dt f := by sorry
