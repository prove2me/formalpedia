-- Prove2me | Theorems.hex_45.hex_2f.Thm_GlobalTheory_T_conjStable_inverseDifferent_and_normIdeal
-- name    : GlobalTheory.T.conjStable_inverseDifferent_and_normIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:26:39.253135+00:00
-- url     : https://prove2.me/theorems/452f772f-b407-558e-bb57-070b686bbd34
-- title:
--   T: conj Stable inverse Different and norm Ideal
-- statement:
--   The T construction uses the conj Stable inverse Different and norm Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjStableInverseDifferentAndNormIdealStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjStableInverseDifferentAndNormIdealStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjStableInverseDifferentAndNormIdeal
import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_3a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjStableInverseDifferentAndNormIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjStable_inverseDifferent_and_normIdeal : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.IsCStable (D := D) ((D.host.ddE : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E))⁻¹ ∧ GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.IsCStable (D := D) (FractionalIdeal.spanSingleton (𝓞 D.host.E)⁰ (((D.host.g 0 * D.host.g 1 : ℕ) : D.host.E))⁻¹ * D.host.AA * D.host.AAbar) := by sorry
