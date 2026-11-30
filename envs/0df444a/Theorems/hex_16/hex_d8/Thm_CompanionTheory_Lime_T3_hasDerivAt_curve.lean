-- Prove2me | Theorems.hex_16.hex_d8.Thm_CompanionTheory_Lime_T3_hasDerivAt_curve
-- name    : CompanionTheory.Lime.T3.hasDerivAt_curve
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:47:17.480613+00:00
-- url     : https://prove2.me/theorems/16d8ae9e-cc17-5ea5-98fe-5678a4537f5b
-- title:
--   T3: has Deriv At curve
-- statement:
--   The T3 construction uses the has Deriv At curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/HasDerivAtCurve.lean#L41-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/HasDerivAtCurve.lean#L41-L64

import Definitions.hex_88.hex_9e.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_IntegrableOfDec
import Definitions.hex_4e.hex_ca.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HasDerivAtCurve
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_34.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_dS_eq_actM
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM dS IsSmoothVecU mem_smD_iff isDerivedOn_smE dS_eq_actM)
variable {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem CompanionTheory.Lime.T3.hasDerivAt_curve (hπ : IsURepOn (UJset ε) π) {v : H} (hv : v ∈ smD ε π) {c : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Y : Matrix (Fin m) (Fin m) ℂ} (h0 : c 0 = 1) (hc : HasDerivAt c Y 0) (hG : ∀ᶠ s in 𝓝 (0 : ℝ), inUJ ε (c s)) :
    HasDerivAt (fun s => π (c s) v) (dS π Y v) 0 := by sorry
