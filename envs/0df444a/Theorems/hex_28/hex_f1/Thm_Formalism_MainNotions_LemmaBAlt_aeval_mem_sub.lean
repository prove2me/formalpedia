-- Prove2me | Theorems.hex_28.hex_f1.Thm_Formalism_MainNotions_LemmaBAlt_aeval_mem_sub
-- name    : Formalism.MainNotions.LemmaBAlt.aeval_mem_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:49:52.643435+00:00
-- url     : https://prove2.me/theorems/28f1ff11-6967-5634-80e6-35edeaa49aa4
-- title:
--   Lemma BAlt: aeval mem sub
-- statement:
--   The Lemma BAlt construction uses the aeval mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L73-L83

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}

theorem Formalism.MainNotions.LemmaBAlt.aeval_mem_sub {τ : Type} (Sg : Subalgebra O (MvPolynomial τ (KK O))) (φ : σ → MvPolynomial τ (KK O))
    (hφ : ∀ v, φ v ∈ Sg) (F : MvPolynomial σ (KK O)) (hF : InA F) :
    (aeval φ : MvPolynomial σ (KK O) →ₐ[KK O] MvPolynomial τ (KK O)) F ∈ Sg := by sorry
