-- Prove2me | Theorems.hex_2a.hex_30.Thm_GlobalTheory_TraceClasses_exists_finite_decomp
-- name    : GlobalTheory.TraceClasses.exists_finite_decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:09:11.741463+00:00
-- url     : https://prove2.me/theorems/2a303d79-9afd-51eb-85eb-ef35e226ab3b
-- title:
--   Trace Classes: exists finite decomp
-- statement:
--   The Trace Classes construction uses the exists finite decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L43-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L43-L74

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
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
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceClasses
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem GlobalTheory.TraceClasses.exists_finite_decomp :
    ∃ ψ : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : {w : HeightOneSpectrum (𝓞 K) // w.under (𝓞 F) = v}),
      v.adicCompletion F ⊗[F] K →+* w.1.adicCompletion K,
      (∀ v w x, ψ v w (1 ⊗ₜ x) = algebraMap K _ x) ∧
      (∀ v, Function.Bijective fun y w => ψ v w y) ∧
      ∀ v w a, a ∈ v.adicCompletionIntegers F → ψ v w (a ⊗ₜ 1) ∈ w.1.adicCompletionIntegers K := by sorry
