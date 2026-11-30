-- Prove2me | Theorems.hex_01.hex_c1.Thm_QEC_Coding_CSSGibbs_gibbs_commute_selected
-- name    : QEC.Coding.CSSGibbs.gibbs_commute_selected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:45:46.99532+00:00
-- url     : https://prove2.me/theorems/01c1350e-2979-40e1-a75a-4a7bf92b3469
-- title:
--   CSSGibbs: gibbs commute selected
-- statement:
--   The CSSGibbs construction uses the gibbs commute selected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Selection.lean#L108-L114
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Selection.lean#L108-L114

import Definitions.hex_d0.hex_06.Def_QEC_Coding_CSS_GibbsSyndrome_Gibbs
import Definitions.hex_ec.hex_8c.Def_QEC_Coding_CSS_GibbsSyndrome_Selection
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.CSSGibbs
open Classical Semantics
open scoped BigOperators
variable {ι κP κQ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κP] [Fintype κQ] [DecidableEq κP] [DecidableEq κQ]
variable (P : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κP)
  (Q : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κQ)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_807a85e857_19
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_807a85e857_20

theorem QEC.Coding.CSSGibbs.gibbs_commute_selected (β : ℝ) (A : Finset (Realizable P Q)) :
    Commute (gibbs P Q β).toOperator (selectedProjector P Q horth A) := by sorry
