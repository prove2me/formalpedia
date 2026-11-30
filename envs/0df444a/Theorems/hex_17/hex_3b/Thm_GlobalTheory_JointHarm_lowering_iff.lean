-- Prove2me | Theorems.hex_17.hex_3b.Thm_GlobalTheory_JointHarm_lowering_iff
-- name    : GlobalTheory.JointHarm.lowering_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:48:52.305479+00:00
-- url     : https://prove2.me/theorems/173bd06c-80d0-5bfa-912d-93165cd2eb2e
-- title:
--   Joint Harm: lowering iff
-- statement:
--   The Joint Harm construction uses the lowering iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L240-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L240-L286

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {p q r s : ℕ}
variable {e : Ln p q r s → σ} (he : Function.Injective e)
include he
omit he
variable {act : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}

theorem GlobalTheory.JointHarm.lowering_iff (e : Ln p q r s → σ) (P : MvPolynomial σ ℂ) :
    (∀ Z : Mat r s, IsPC Z → (∑ a, ∑ c, ∑ d, if linePos ((a, c) : Ln p q r s) then 0 else
      -Z c d • pderiv (e (a, c)) (pderiv (e (a, d)) P)) = 0) ↔
    P ∈ harmSub (zA e) (zB e) ⊓ harmSub (zC e) (zD e) := by sorry
