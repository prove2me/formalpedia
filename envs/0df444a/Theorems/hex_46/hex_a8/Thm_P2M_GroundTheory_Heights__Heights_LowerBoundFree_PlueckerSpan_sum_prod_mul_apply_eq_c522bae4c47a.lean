-- Prove2me | Theorems.hex_46.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_sum_prod_mul_apply_eq_c522bae4c47a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_sum_prod_mul_apply_eq_c522bae4c47a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:23:22.755682+00:00
-- url     : https://prove2.me/theorems/46a8f50f-9b32-4846-b710-0cb4cf3de99d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span sum prod mul apply eq c522bae4c47a: P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span sum prod mul apply eq c522bae4
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span sum prod mul apply eq c522bae4c47a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span sum prod mul apply eq c522bae4c47a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPlueckerSpan.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPlueckerSpan.lean#L36-L62

import Mathlib
import Definitions.hex_f7.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerSpan
import Definitions.hex_bf.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPlueckerSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerSpan

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_sum_prod_mul_apply_eq_c522bae4c47a {Ω R E : Type} [Field Ω] [CommRing R] [Algebra Ω R] [AddCommGroup E] [Module Ω E]
    {s N : ℕ} (e : Module.Basis (Fin N) Ω E) (M : Matrix (Fin s) (Fin N) R)
    (φ : Module.Dual Ω (⋀[Ω]^s E)) :
    ∑ c : Fin s → Fin N, (∏ a, M a (c a)) * algebraMap Ω R (φ (exteriorPower.ιMulti Ω s (e ∘ c))) =
      ∑ T : Set.powersetCard (Fin N) s, algebraMap Ω R (φ (e.exteriorPower s T)) *
        (Matrix.of fun a j => M a (Set.powersetCard.ofFinEmbEquiv.symm T j)).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PlueckerSpan».«sum_prod_mul_apply_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_sum_prod_mul_apply_eq_c522bae4c47a
