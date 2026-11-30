-- Prove2me | Theorems.hex_24.hex_d8.Thm_GlobalTheory_JointHarm_degree_eq_blocks
-- name    : GlobalTheory.JointHarm.degree_eq_blocks
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:15:02.471578+00:00
-- url     : https://prove2.me/theorems/24d8bdea-bd87-5d9b-90ff-eda821304a60
-- title:
--   Joint Harm: degree eq blocks
-- statement:
--   The Joint Harm construction uses the degree eq blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L218-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L218-L222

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

theorem GlobalTheory.JointHarm.degree_eq_blocks [Fintype σ] (he : Function.Bijective e) (m : σ →₀ ℕ) :
    m.degree = ∑ t, (∑ i, m (zA e (i, t)) + ∑ i, m (zB e (i, t))) +
      ∑ t, (∑ i, m (zC e (i, t)) + ∑ i, m (zD e (i, t))) := by sorry
