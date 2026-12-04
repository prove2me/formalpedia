-- Prove2me | Theorems.hex_01.hex_2e.Thm_GlobalTheory_IntegralFractionLift_inertia_surjective
-- name    : GlobalTheory.IntegralFractionLift.inertia_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:07:16.057214+00:00
-- url     : https://prove2.me/theorems/012e1237-5f7b-5873-a256-760de41af8d4
-- title:
--   Integral Fraction Lift: inertia surjective
-- statement:
--   The Integral Fraction Lift construction uses the inertia surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForall.lean#L291-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForall.lean#L291-L299

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory GlobalTheory.IntegralFractionLift

theorem GlobalTheory.IntegralFractionLift.inertia_surjective : ∀ (R K Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (V : ValuationSubring Ω), GlobalTheory.Published.AbVarRed.IsAbove R K (ValuationSubring.toSubring V) →
    ∀ (L : IntermediateField K Ω) [FiniteDimensional K ↥L] [IsGalois K ↥L],
    ∀ τ ∈ GlobalTheory.Published.AbVarRed.inertia K (ValuationSubring.comap V (algebraMap (↥L) Ω)),
      ∃ σ ∈ GlobalTheory.Published.AbVarRed.inertia K V,
        ∀ (y : ↥L), (σ : Ω → Ω) (↑y : Ω) = (↑((τ : ↥L → ↥L) y) : Ω) := by sorry
