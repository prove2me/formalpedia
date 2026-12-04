-- Prove2me | Theorems.hex_21.hex_f5.Thm_GlobalTheory_JetAlg_monomial_mem
-- name    : GlobalTheory.JetAlg.monomial_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:57:39.475121+00:00
-- url     : https://prove2.me/theorems/21f5482d-fa75-51fa-843d-6b81600b4b9b
-- title:
--   Jet Alg: monomial mem
-- statement:
--   The Jet Alg construction uses the monomial mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L16-L18

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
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
open GlobalTheory GlobalTheory.JetAlg
open Formalism.L2.DIV Formalism.BasicNotions

theorem GlobalTheory.JetAlg.monomial_mem {σ : Type} (u : σ →₀ ℕ) {c : ℂ} (hc : IsAlgebraic ℚ c) :
    monomial u c ∈ algPol σ := by sorry
