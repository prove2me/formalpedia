-- Prove2me | Theorems.hex_1a.hex_63.Thm_GlobalTheory_HolRead_Holo_differentiableAt_of_chart
-- name    : GlobalTheory.HolRead.Holo.differentiableAt_of_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:51:43.768498+00:00
-- url     : https://prove2.me/theorems/1a635262-db66-5a85-a404-3f6fe75765bc
-- title:
--   Holo: differentiable At of chart
-- statement:
--   The Holo construction uses the differentiable At of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFramesOfKilledNilpotentDerivativ.lean#L16-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFramesOfKilledNilpotentDerivativ.lean#L16-L48

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem GlobalTheory.HolRead.Holo.differentiableAt_of_chart (Φ : V → V) (G F : V → ℂ) (M : V →L[ℝ] ℂ)
    (hΦ : HasStrictFDerivAt Φ (ContinuousLinearMap.id ℝ V) 0) (hF : HasFDerivAt F M 0)
    (hGF : ∀ᶠ w in 𝓝 (0 : V), G (Φ w) = F w) (hM : ∀ v, M (Complex.I • v) = Complex.I * M v) :
    DifferentiableAt ℂ G (Φ 0) := by sorry
