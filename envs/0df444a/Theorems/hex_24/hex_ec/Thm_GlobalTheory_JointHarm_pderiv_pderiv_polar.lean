-- Prove2me | Theorems.hex_24.hex_ec.Thm_GlobalTheory_JointHarm_pderiv_pderiv_polar
-- name    : GlobalTheory.JointHarm.pderiv_pderiv_polar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:44.363806+00:00
-- url     : https://prove2.me/theorems/24ec9792-7dc4-5b4c-bec0-f058529a019a
-- title:
--   Joint Harm: pderiv pderiv polar
-- statement:
--   The Joint Harm construction uses the pderiv pderiv polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L21-L26

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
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
variable {σ : Type} {k l n : ℕ}

theorem GlobalTheory.JointHarm.pderiv_pderiv_polar [DecidableEq σ] (u v a b : σ) (P : MvPolynomial σ ℂ) :
    pderiv u (pderiv v (X a * pderiv b P)) = X a * pderiv b (pderiv u (pderiv v P)) +
      (if u = a then pderiv b (pderiv v P) else 0) +
      (if v = a then pderiv u (pderiv b P) else 0) := by sorry
