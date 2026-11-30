-- Prove2me | Theorems.hex_24.hex_51.Thm_GlobalTheory_AdelicU_absFin_sum_le
-- name    : GlobalTheory.AdelicU.absFin_sum_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:43:42.026348+00:00
-- url     : https://prove2.me/theorems/2451ba9a-054f-4068-a69f-c5edab5ebd74
-- title:
--   Adelic U: abs Fin sum le
-- statement:
--   The Adelic U construction uses the abs Fin sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L142-L144

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.AdelicU.absFin_sum_le {ι : Type} (s : Finset ι) (f : ι → Fv F v ⊗[F] E) {c : ℝ≥0}
    (h : ∀ i ∈ s, absFin F v (f i) ≤ c) : absFin F v (∑ i ∈ s, f i) ≤ c := by sorry
