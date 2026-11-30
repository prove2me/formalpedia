-- Prove2me | Theorems.hex_00.hex_15.Thm_GlobalTheory_TraceClasses_isValue_of_mk_eq
-- name    : GlobalTheory.TraceClasses.isValue_of_mk_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:12:55.144625+00:00
-- url     : https://prove2.me/theorems/0015d4a5-61cd-50a6-af66-588fef650261
-- title:
--   Trace Classes: is Value of mk eq
-- statement:
--   The Trace Classes construction uses the is Value of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L452-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L452-L456

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ) {d : plus P}
  (hd : (d : Fld P) = algebraMap E _ θ * algebraMap E _ θ)
include h0 hθ
include hd

theorem GlobalTheory.TraceClasses.isValue_of_mk_eq (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k] {u x : (k ⊗[(maximalRealSubfield E)] plus P)ˣ}
    (h : (u : NormClass P k) = x) (hu : IsValue (1 ⊗ₜ d) u.1) : IsValue (1 ⊗ₜ d) x.1 := by sorry
