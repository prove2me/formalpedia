-- Prove2me | Theorems.hex_26.hex_af.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_norm_fderiv_chart_le
-- name    : PositivityTheory.jumpWindows.InverseDerivativeContinuity.norm_fderiv_chart_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:13:58.949065+00:00
-- url     : https://prove2.me/theorems/26afbf2d-d93f-571b-8f0f-c05647bc92e2
-- title:
--   Inverse Derivative Continuity: norm fderiv chart le
-- statement:
--   The Inverse Derivative Continuity construction uses the norm fderiv chart le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L83-L91

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_22.hex_b4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InverseDerivativeContinuity
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.InverseDerivativeContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem PositivityTheory.jumpWindows.InverseDerivativeContinuity.norm_fderiv_chart_le {f : GA E a → ℂ} (hf : f ∈ Sm E a) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ Z h, ‖lieD Z f h‖ ≤ K * ‖Z‖) (g : GA E a) {x : Lie E a} (hx : x ∈ invSet E a) :
    ‖fderiv ℝ (chart f g) x‖ ≤ K * (a * ‖invL x‖) := by sorry
