-- Prove2me | Theorems.hex_14.hex_87.Thm_GlobalTheory_CompletedBasis_rhoBase_apply
-- name    : GlobalTheory.CompletedBasis.rhoBase_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:23.547915+00:00
-- url     : https://prove2.me/theorems/14878469-b6fd-5b62-a48b-ba7ecff7c3cb
-- title:
--   Completed Basis: rho Base apply
-- statement:
--   The Completed Basis construction uses the rho Base apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingIntClosure.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingIntClosure.lean#L210-L213

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ShapeDegreeParity
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TeichmullerFactorisation
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
import Definitions.hex_44.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingIntClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.InertCompare Classical
open GlobalTheory GlobalTheory.CompletedBasis
variable (D : D7) {l : ℕ} [Fact l.Prime] (lam : Qbar →+* ℂ_[l])

theorem GlobalTheory.CompletedBasis.rhoBase_apply (x : D.host.E) : rhoBase D lam x = lamC lam (D.host.φ₀ x) := by sorry
