-- Prove2me | Theorems.hex_13.hex_c6.Thm_GlobalTheory_l2ball_sq_mul_vol_le
-- name    : GlobalTheory.l2ball_sq_mul_vol_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:38:15.429255+00:00
-- url     : https://prove2.me/theorems/13c6b04c-43f8-51b4-8e3b-1f5b343bffa2
-- title:
--   Global Theory: l2ball sq mul vol le
-- statement:
--   The Global Theory construction uses the l2ball sq mul vol le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicValueDerivativeL2Ball.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicValueDerivativeL2Ball.lean#L14-L43

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_3d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFderivLeOfBoundedGen
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicValueDerivativeL2Ball
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory
noncomputable section

theorem GlobalTheory.l2ball_sq_mul_vol_le {n : ℕ} {x : V n} {s : ℝ} (u : V n → ℂ)
    (hu : DifferentiableOn ℂ u (ball x s)) :
    ENNReal.ofReal (‖u x‖ ^ 2) * volume (ball (0 : V n) s) ≤
      ∫⁻ v in ball x s, ENNReal.ofReal (‖u v‖ ^ 2) := by sorry
