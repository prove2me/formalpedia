-- Prove2me | Theorems.hex_2f.hex_f0.Thm_GlobalTheory_TraceClasses_congrOver_of_mk_eq
-- name    : GlobalTheory.TraceClasses.congrOver_of_mk_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:12:07.316167+00:00
-- url     : https://prove2.me/theorems/2ff08400-0481-5b6a-96cf-6a44a1363dcc
-- title:
--   Trace Classes: congr Over of mk eq
-- statement:
--   The Trace Classes construction uses the congr Over of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L398-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L398-L401

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)

theorem GlobalTheory.TraceClasses.congrOver_of_mk_eq (B : Module.Basis (Fin r) E (Fld P)) (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
    {G : Matrix (Fin r) (Fin r) E} {t : (plus P)ˣ} {s : (k ⊗[(maximalRealSubfield E)] plus P)ˣ}
    (h : (unitOf P k t : NormClass P k) = s) (hs : Isometric P k G s) : CongrOver k G (gramRat P B t) := by sorry
