-- Prove2me | Theorems.hex_1d.hex_cd.Thm_GlobalTheory_span_image_span_eq_of_integral
-- name    : GlobalTheory.span_image_span_eq_of_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:41:17.013812+00:00
-- url     : https://prove2.me/theorems/1dcd2d55-5fff-4297-86e8-327089b6fe95
-- title:
--   Global Theory: span image span eq of integral
-- statement:
--   The Global Theory construction uses the span image span eq of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanImageSemilinearLatticeEq.lean#L6-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanImageSemilinearLatticeEq.lean#L6-L24

import Mathlib
import Definitions.hex_90.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanImageSemilinearLatticeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.span_image_span_eq_of_integral (K : Type) [Field K] [NumberField K] (O : Type) [CommRing O] [IsDomain O]
    (e : K →+* FractionRing O) (V V' : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module (FractionRing O) V'] [Module O V']
    [IsScalarTower O (FractionRing O) V'] (iV : V →ₛₗ[e] V')
    (he : ∀ a : 𝓞 K, e (a : K) ∈ (algebraMap O (FractionRing O)).range) (S : Set V) :
    Submodule.span O (iV '' (Submodule.span (𝓞 K) S : Set V)) = Submodule.span O (iV '' S) := by sorry
