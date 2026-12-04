-- Prove2me | Theorems.hex_25.hex_9b.Thm_GlobalTheory_TypeSum_CoefLow_wcomp_apply
-- name    : GlobalTheory.TypeSum.CoefLow.wcomp_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:04.695206+00:00
-- url     : https://prove2.me/theorems/259b5550-9694-5acd-bebc-b9f4f3ee14a1
-- title:
--   Coef Low: wcomp apply
-- statement:
--   The Coef Low construction uses the wcomp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefBoundOfCasselmanWallach.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefBoundOfCasselmanWallach.lean#L65-L66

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

theorem GlobalTheory.TypeSum.CoefLow.wcomp_apply {I : Type} (c : I → ℂ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ i, ‖c i‖ ≤ B) (φ : I → I) (F : Bd I) (i : I) :
    wcomp c B hB0 hB φ F i = c i * F (φ i) := by sorry
