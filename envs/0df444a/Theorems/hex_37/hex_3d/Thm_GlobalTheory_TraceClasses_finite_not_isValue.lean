-- Prove2me | Theorems.hex_37.hex_3d.Thm_GlobalTheory_TraceClasses_finite_not_isValue
-- name    : GlobalTheory.TraceClasses.finite_not_isValue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:19.033591+00:00
-- url     : https://prove2.me/theorems/373ddf39-cb70-532d-af29-9c56c8c3e822
-- title:
--   Trace Classes: finite not is Value
-- statement:
--   The Trace Classes construction uses the finite not is Value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L464-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L464-L473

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

theorem GlobalTheory.TraceClasses.finite_not_isValue
    (x : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), (v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] plus P)ˣ)
    (hu : {v | ¬ IsUnitClass P v (x v)}.Finite) : {v | ¬ IsValue (1 ⊗ₜ d) (x v).1}.Finite := by sorry
