-- Prove2me | Theorems.hex_11.hex_b4.Thm_GlobalTheory_JointHarm_Minor_rowDer_lead_of_lt
-- name    : GlobalTheory.JointHarm.Minor.rowDer_lead_of_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:12:58.028976+00:00
-- url     : https://prove2.me/theorems/11b4e602-29c5-5e3f-8f85-ab034fc62a93
-- title:
--   Minor: row Der lead of lt
-- statement:
--   The Minor construction uses the row Der lead of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L142-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L142-L157

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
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

theorem GlobalTheory.JointHarm.Minor.rowDer_lead_of_lt (z : Fin p × Fin r → σ) (hz : Function.Injective z) {n : ℕ}
    (hp : n ≤ p) (hr : n ≤ r) {a b : Fin p} (hab : a < b) :
    rowDer z a b (lead z hp hr) = (0 : ℂ) • lead z hp hr := by sorry
