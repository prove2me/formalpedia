-- Prove2me | solution 1 for CompanionTheory.Lime.T3.nG_le_embG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:55:53.524178+00:00
-- url     : https://prove2.me/submissions/bae6a3be-c32f-4222-9dab-dae4654debd3

import Definitions.hex_bb.hex_e6.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OrbitDeriv
import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HIntegrability
import Theorems.hex_e3.hex_49.Thm_CompanionTheory_Lime_T3_hs_block
import Theorems.hex_09.hex_05.Thm_CompanionTheory_Lime_T3_uMat_embG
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
namespace CompanionTheory.Lime.T3
theorem _root_.solution (hF : Fits ε ε' e) (h : UJ ε') : nG h ≤ nG (embG hF h) := by
  unfold nG
  rw [uMat_embG, emb, hs_block]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
end CompanionTheory.Lime.T3
