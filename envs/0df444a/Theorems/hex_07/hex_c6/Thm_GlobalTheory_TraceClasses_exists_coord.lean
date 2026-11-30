-- Prove2me | Theorems.hex_07.hex_c6.Thm_GlobalTheory_TraceClasses_exists_coord
-- name    : GlobalTheory.TraceClasses.exists_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:11.195472+00:00
-- url     : https://prove2.me/theorems/07c6031e-85ae-570a-8196-39f96be62a96
-- title:
--   Trace Classes: exists coord
-- statement:
--   The Trace Classes construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L183-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L183-L206

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord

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
variable (B : Module.Basis (Fin r) E (Fld P)) (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]

theorem GlobalTheory.TraceClasses.exists_coord : ∃ ψ : (k ⊗[(maximalRealSubfield E)] Fld P) ≃+ (Fin r → k ⊗[(maximalRealSubfield E)] E),
    (∀ e y, ψ (inclBase P k e * y) = e • ψ y) ∧
      ∀ y, y = ∑ i, inclBase P k (ψ y i) * 1 ⊗ₜ B i := by sorry
