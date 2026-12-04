-- Prove2me | Theorems.hex_0c.hex_f2.Thm_GlobalTheory_HeightCounting_FitTw_cpow_sqrt
-- name    : GlobalTheory.HeightCounting.FitTw.cpow_sqrt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:53:19.76129+00:00
-- url     : https://prove2.me/theorems/0cf25bc5-8d7b-5899-825c-b33944c0de6f
-- title:
--   Fit Tw: cpow sqrt
-- statement:
--   The Fit Tw construction uses the cpow sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L71-L77

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1

theorem GlobalTheory.HeightCounting.FitTw.cpow_sqrt (q r t : ℕ) :
    ((q : ℕ) : ℂ) ^ ((((t : ℝ) - 1) / 2 + (1 - ((r + t : ℕ) : ℝ)) / 2 : ℝ) : ℂ) = (Real.sqrt q : ℂ) ^ (-(r : ℤ)) := by sorry
