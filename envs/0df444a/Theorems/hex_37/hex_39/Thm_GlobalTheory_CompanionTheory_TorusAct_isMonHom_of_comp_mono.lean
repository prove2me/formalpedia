-- Prove2me | Theorems.hex_37.hex_39.Thm_GlobalTheory_CompanionTheory_TorusAct_isMonHom_of_comp_mono
-- name    : GlobalTheory.CompanionTheory.TorusAct.isMonHom_of_comp_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:41:37.191395+00:00
-- url     : https://prove2.me/theorems/37396cee-5b2a-5fd2-8478-e19f004e905d
-- title:
--   Torus Act: is Mon Hom of comp mono
-- statement:
--   The Torus Act construction uses the is Mon Hom of comp mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusExtensionModuleStructure.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusExtensionModuleStructure.lean#L13-L20

import Mathlib
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_ac.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionModuleStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusAct

theorem GlobalTheory.CompanionTheory.TorusAct.isMonHom_of_comp_mono {C : Type*} [Category C] [CartesianMonoidalCategory C] {T G : C}
    [MonObj T] [MonObj G] (i : T ⟶ G) [IsMonHom i] [Mono i] (f : G ⟶ G) [IsMonHom f] (u : T ⟶ T)
    (h : u ≫ i = i ≫ f) : IsMonHom u := by sorry
