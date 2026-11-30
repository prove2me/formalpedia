-- Prove2me | Theorems.hex_14.hex_21.Thm_GlobalTheory_TraceClasses_mem_norms_iff
-- name    : GlobalTheory.TraceClasses.mem_norms_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:49.016728+00:00
-- url     : https://prove2.me/theorems/14213578-5faf-50ad-9532-f64c88db2b79
-- title:
--   Trace Classes: mem norms iff
-- statement:
--   The Trace Classes construction uses the mem norms iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L100-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L100-L132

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
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ)
include h0 hθ
variable (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]

theorem GlobalTheory.TraceClasses.mem_norms_iff {d : plus P} (hd : (d : Fld P) = algebraMap E _ θ * algebraMap E _ θ)
    (x : (k ⊗[(maximalRealSubfield E)] plus P)ˣ) :
    x ∈ norms P k ↔ IsValue (1 ⊗ₜ d) (x : k ⊗[(maximalRealSubfield E)] plus P) := by sorry
