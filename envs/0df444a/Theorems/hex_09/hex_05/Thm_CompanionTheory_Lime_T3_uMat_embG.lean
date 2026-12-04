-- Prove2me | Theorems.hex_09.hex_05.Thm_CompanionTheory_Lime_T3_uMat_embG
-- name    : CompanionTheory.Lime.T3.uMat_embG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:36:38.952663+00:00
-- url     : https://prove2.me/theorems/09051b66-0410-5f59-8453-9633453ebf01
-- title:
--   T3: u Mat emb G
-- statement:
--   The T3 construction uses the u Mat emb G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/HIntegrability.lean#L52-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/HIntegrability.lean#L52-L52

import Definitions.hex_bb.hex_e6.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OrbitDeriv
import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HIntegrability
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}

theorem CompanionTheory.Lime.T3.uMat_embG (hF : Fits ε ε' e) (h : UJ ε') : uMat (embG hF h) = emb e (uMat h) := by sorry
