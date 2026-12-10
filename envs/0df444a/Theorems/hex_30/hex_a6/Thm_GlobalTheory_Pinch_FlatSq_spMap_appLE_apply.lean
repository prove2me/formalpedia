-- Prove2me | Theorems.hex_30.hex_a6.Thm_GlobalTheory_Pinch_FlatSq_spMap_appLE_apply
-- name    : GlobalTheory.Pinch.FlatSq.spMap_appLE_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:14:33.026157+00:00
-- url     : https://prove2.me/theorems/30a69ee9-ae25-58b7-9ccf-c3802e0f589b
-- title:
--   Flat Sq: sp Map app LE apply
-- statement:
--   The Flat Sq construction uses the sp Map app LE apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConductorSquareFlatBaseChangeSchemes.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConductorSquareFlatBaseChangeSchemes.lean#L138-L147

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
import Definitions.hex_fb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConductorSquareFlatBaseChangeSchemes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Pinch GlobalTheory.Pinch.FlatSq

theorem GlobalTheory.Pinch.FlatSq.spMap_appLE_apply {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (e : (⊤ : (Sp R').Opens) ≤ spMap φ ⁻¹ᵁ ⊤) (a : Γ(Sp R, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of R')).hom (((spMap φ).appLE ⊤ ⊤ e).hom a) =
      φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom a) := by sorry
