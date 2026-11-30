-- Prove2me | Theorems.hex_1c.hex_aa.Thm_GlobalTheory_TraceClasses_form_of_local
-- name    : GlobalTheory.TraceClasses.form_of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:08.857279+00:00
-- url     : https://prove2.me/theorems/1caafbc2-ac0d-5c8b-b5a3-a7b981c5d0fe
-- title:
--   Trace Classes: form of local
-- statement:
--   The Trace Classes construction uses the form of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L262-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L262-L274

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {F K}
variable {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  (e : Module.Basis (Fin 2) K L) (h0 : e 0 = 1) {d : K} (h1 : e 1 * e 1 = algebraMap K L d)
include h0 h1

theorem GlobalTheory.TraceClasses.form_of_local (t : Kˣ)
    (hf : ∀ v : HeightOneSpectrum (𝓞 F),
      IsValue (1 ⊗ₜ d) (1 ⊗ₜ (t : K) : v.adicCompletion F ⊗[F] K))
    (hi : ∀ v : InfinitePlace F, IsValue (1 ⊗ₜ d) (1 ⊗ₜ (t : K) : v.Completion ⊗[F] K)) :
    IsValue d (t : K) := by sorry
