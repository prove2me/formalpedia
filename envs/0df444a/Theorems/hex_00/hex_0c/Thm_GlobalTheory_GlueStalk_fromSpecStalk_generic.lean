-- Prove2me | Theorems.hex_00.hex_0c.Thm_GlobalTheory_GlueStalk_fromSpecStalk_generic
-- name    : GlobalTheory.GlueStalk.fromSpecStalk_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:49.144935+00:00
-- url     : https://prove2.me/theorems/000c2cde-4dc8-5adf-98ef-5a3650216c6e
-- title:
--   Glue Stalk: from Spec Stalk generic
-- statement:
--   The Glue Stalk construction uses the from Spec Stalk generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMorphismOfStalkMaps.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMorphismOfStalkMaps.lean#L20-L40

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMorphismOfStalkMaps
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GlueStalk

theorem GlobalTheory.GlueStalk.fromSpecStalk_generic {T S P : Scheme.{0}} (h : ∀ x : T, Spec (T.presheaf.stalk x) ⟶ S)
    (H : ∀ (x ξ : T) (e : ξ ⤳ x), (∀ y, y ⤳ ξ → y = ξ) → Spec.map (T.presheaf.stalkSpecializes e) ≫ h x = h ξ)
    (V : T.Opens) [IsIntegral V] {x : T} (hx : x ∈ V) (f : V.toScheme ⟶ S)
    (hf : V.fromSpecStalkOfMem x hx ≫ f = h x) [IsIntegral P] (j : P ⟶ V) (k : P ⟶ T) [IsOpenImmersion k]
    (hk : j ≫ V.ι = k) :
    P.fromSpecStalk (genericPoint P) ≫ j ≫ f =
      Spec.map (k.stalkMap (genericPoint P)) ≫ h (k (genericPoint P)) := by sorry
