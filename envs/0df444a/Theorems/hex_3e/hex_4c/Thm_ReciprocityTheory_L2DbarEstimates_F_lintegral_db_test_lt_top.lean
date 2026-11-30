-- Prove2me | Theorems.hex_3e.hex_4c.Thm_ReciprocityTheory_L2DbarEstimates_F_lintegral_db_test_lt_top
-- name    : ReciprocityTheory.L2DbarEstimates.F.lintegral_db_test_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:08:34.365084+00:00
-- url     : https://prove2.me/theorems/3e4c2542-9e51-5e67-a772-3408ccc459c7
-- title:
--   F: lintegral db test lt top
-- statement:
--   The F construction uses the lintegral db test lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L175-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L175-L199

import Definitions.hex_2e.hex_87.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedSt
import Definitions.hex_c3.hex_7b.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ExistsLintegralCompactLe
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.lintegral_db_test_lt_top (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (z : M → V n)
    (hz : IsLocalHomeomorph z) (ψ : M → ℝ) (hψ : Continuous ψ) (φ : M → ℂ)
    (hφ : IsTest n z φ) (j : Fin n) :
    ∫⁻ x, ENNReal.ofReal (‖db n z j φ x‖ ^ 2 * Real.exp (ψ x)) ∂vol n z < ⊤ := by sorry
