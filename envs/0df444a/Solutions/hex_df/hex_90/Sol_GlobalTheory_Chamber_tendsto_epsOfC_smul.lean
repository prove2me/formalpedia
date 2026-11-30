-- Prove2me | solution 1 for GlobalTheory.Chamber.tendsto_epsOfC_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:47:06.510903+00:00
-- url     : https://prove2.me/submissions/73e0456d-3961-451a-b8f1-34b3f7ca99dd

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_55.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormulaStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_dc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSum
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_e4.hex_75.Thm_GlobalTheory_Chamber_epsOfC_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber
namespace GlobalTheory.Chamber
theorem _root_.solution {k : ℕ} (s : Finset (SV k)) (b : SV k → A0 k) (l m : A0 k)
    (h : ∀ u ∈ s, ⟪l, b u⟫_ℝ ≠ 0) :
    Tendsto (fun t : ℝ => epsOfC s b l (t • m)) (𝓝 0) (𝓝 (epsOf s b l)) := by
  have hc : ContinuousAt (fun t : ℝ => epsOfC s b l (t • m)) 0 := by
    unfold epsOfC
    refine continuousAt_const.mul (tendsto_finsetProd _ fun u hu => ?_)
    refine ContinuousAt.inv₀ (f := fun t : ℝ => Complex.I * (⟪l, b u⟫_ℝ : ℝ) - (⟪t • m, b u⟫_ℝ : ℝ)) (by fun_prop) ?_
    simpa using h u hu
  simpa [epsOfC_zero] using hc.tendsto
end GlobalTheory.Chamber
