-- Prove2me | Theorems.hex_30.hex_a8.Thm_GlobalTheory_HolDS_eq_zero_of_eval_zOf
-- name    : GlobalTheory.HolDS.eq_zero_of_eval_zOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:29.760253+00:00
-- url     : https://prove2.me/theorems/30a8cb55-a025-527d-b427-fab03e8a933f
-- title:
--   Hol DS: eq zero of eval z Of
-- statement:
--   The Hol DS construction uses the eq zero of eval z Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PosDefOneSubOfSumSqLt.lean#L71-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PosDefOneSubOfSumSqLt.lean#L71-L89

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PosDefOneSubOfSumSqLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.HolDS

theorem GlobalTheory.HolDS.eq_zero_of_eval_zOf (p q : ℕ) (P : PolB p q)
    (h : ∀ x : Mat p q, InU x → MvPolynomial.eval (zOf x) P = 0) : P = 0 := by sorry
