-- Prove2me | Theorems.hex_26.hex_09.Thm_GlobalTheory_JointHarm_Minor_lead_swap
-- name    : GlobalTheory.JointHarm.Minor.lead_swap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:12:57.715565+00:00
-- url     : https://prove2.me/theorems/260996ff-5398-52d3-a9bf-5866187d7065
-- title:
--   Minor: lead swap
-- statement:
--   The Minor construction uses the lead swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L115-L119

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

theorem GlobalTheory.JointHarm.Minor.lead_swap (z : Fin p × Fin r → σ) {n : ℕ} (hp : n ≤ p) (hr : n ≤ r) :
    lead (fun w : Fin r × Fin p => z w.swap) hr hp = lead z hp hr := by sorry
