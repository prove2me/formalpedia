-- Prove2me | Theorems.hex_06.hex_61.Thm_GlobalTheory_JetTransport_multiIndexFactorial_add_single
-- name    : GlobalTheory.JetTransport.multiIndexFactorial_add_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:12:37.904281+00:00
-- url     : https://prove2.me/theorems/06619d3b-f607-58f9-87ba-e553b74f1595
-- title:
--   Jet Transport: multi Index Factorial add single
-- statement:
--   The Jet Transport construction uses the multi Index Factorial add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IteratedFDerivAlgebraicDirectionsJetTransport.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IteratedFDerivAlgebraicDirectionsJetTransport.lean#L17-L30

import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedFDerivAlgebraicDirectionsJetTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
noncomputable section
open GlobalTheory GlobalTheory.JetTransport
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.JetTransport.multiIndexFactorial_add_single (n : σ →₀ ℕ) (k : σ) :
    (factP (n + Finsupp.single k 1) : ℂ_[p]) = factP n * ((n k : ℂ_[p]) + 1) := by sorry
