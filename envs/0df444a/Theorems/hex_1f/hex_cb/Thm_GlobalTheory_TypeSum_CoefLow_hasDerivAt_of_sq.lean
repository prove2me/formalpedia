-- Prove2me | Theorems.hex_1f.hex_cb.Thm_GlobalTheory_TypeSum_CoefLow_hasDerivAt_of_sq
-- name    : GlobalTheory.TypeSum.CoefLow.hasDerivAt_of_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:05:36.848392+00:00
-- url     : https://prove2.me/theorems/1fcbe876-cf37-5110-b0c6-f74ee1564a95
-- title:
--   Coef Low: has Deriv At of sq
-- statement:
--   The Coef Low construction uses the has Deriv At of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefBoundOfCasselmanWallach.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefBoundOfCasselmanWallach.lean#L33-L42

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInnerApprox
import Definitions.hex_c5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKFinDRep
import Definitions.hex_cb.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CasselmanWallachExtensionBanachTargetStatement
import Definitions.hex_9c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAveragedOperatorMappingToKFiniteStatement
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology ENNReal
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CoefLow

theorem GlobalTheory.TypeSum.CoefLow.hasDerivAt_of_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E} {F' : E} {K : ℝ}
    (h : ∀ t, |t| ≤ 1 → ‖F t - F 0 - t • F'‖ ≤ K * t ^ 2) : HasDerivAt F F' 0 := by sorry
