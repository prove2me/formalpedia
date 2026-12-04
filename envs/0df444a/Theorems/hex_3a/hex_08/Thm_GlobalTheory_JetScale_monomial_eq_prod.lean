-- Prove2me | Theorems.hex_3a.hex_08.Thm_GlobalTheory_JetScale_monomial_eq_prod
-- name    : GlobalTheory.JetScale.monomial_eq_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:10:46.484512+00:00
-- url     : https://prove2.me/theorems/3a088fbc-7ac4-5963-818b-e30906b1c356
-- title:
--   Jet Scale: monomial eq prod
-- statement:
--   The Jet Scale construction uses the monomial eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L17-L19

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_d3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaJetMapWeightedTableScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetScale
variable {σ : Type} [Fintype σ]

theorem GlobalTheory.JetScale.monomial_eq_prod (s : σ →₀ ℕ) (r : ℂ) :
    (monomial s r : MvPolynomial σ ℂ) = C r * ∏ v, X v ^ s v := by sorry
