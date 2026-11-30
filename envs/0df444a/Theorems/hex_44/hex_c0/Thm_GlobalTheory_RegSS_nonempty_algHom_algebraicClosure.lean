-- Prove2me | Theorems.hex_44.hex_c0.Thm_GlobalTheory_RegSS_nonempty_algHom_algebraicClosure
-- name    : GlobalTheory.RegSS.nonempty_algHom_algebraicClosure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:04:46.223828+00:00
-- url     : https://prove2.me/theorems/44c021e1-12d9-4923-a2cc-4686529b2093
-- title:
--   Reg SS: nonempty alg Hom algebraic Closure
-- statement:
--   The Reg SS construction uses the nonempty alg Hom algebraic Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateFactorPointsSeparate.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateFactorPointsSeparate.lean#L12-L18

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_d5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateFactorPointsSeparate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.RegSS GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS

theorem GlobalTheory.RegSS.nonempty_algHom_algebraicClosure (F A : Type) [Field F] [CommRing A] [Algebra F A]
    [Module.Finite F A] [Nontrivial A] : Nonempty (A →ₐ[F] AlgebraicClosure F) := by sorry
