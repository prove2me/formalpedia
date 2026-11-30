-- Prove2me | Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
-- name    : P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:12:45.574762+00:00
-- url     : https://prove2.me/theorems/0927e808-0fe2-5998-b39c-17219f7ef042
-- title:
--   P2 M Global Theory Joint Harm Minor what  15a22b439849: P2 M Global Theory Joint Harm Minor what  15a22b439849
-- statement:
--   The P2 M Global Theory Joint Harm Minor what  15a22b439849 construction uses the P2 M Global Theory Joint Harm Minor what  15a22b439849 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L203-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L203-L227

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor
variable {σ : Type} {p r : ℕ}

theorem P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849 (z : Fin p × Fin r → σ) (hz : Function.Injective z) (α : ℕ → ℕ) (hα : Antitone α)
    (m : ℕ) (h0 : ∀ i, m ≤ i → α i = 0) (hp : ∀ i : Fin m, i.val + 1 ≤ p)
    (hr : ∀ i : Fin m, i.val + 1 ≤ r) :
    (∀ a b : Fin p, a < b →
      rowOp ℂ z a b (∏ i : Fin m, lead z (hp i) (hr i) ^ (α i - α (i + 1))) = 0) ∧
    ∀ a : Fin p, rowOp ℂ z a a (∏ i : Fin m, lead z (hp i) (hr i) ^ (α i - α (i + 1))) =
      (α a : ℂ) • ∏ i : Fin m, lead z (hp i) (hr i) ^ (α i - α (i + 1)) := by sorry

alias «GlobalTheory».«JointHarm».«Minor».«what₂» := P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
