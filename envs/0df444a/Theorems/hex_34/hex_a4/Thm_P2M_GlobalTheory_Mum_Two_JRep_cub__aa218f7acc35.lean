-- Prove2me | Theorems.hex_34.hex_a4.Thm_P2M_GlobalTheory_Mum_Two_JRep_cub__aa218f7acc35
-- name    : P2M_GlobalTheory_Mum_Two_JRep_cub__aa218f7acc35
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:49:50.301469+00:00
-- url     : https://prove2.me/theorems/34a4bc6a-0c4f-549d-bda8-dfe0fb95fa62
-- title:
--   P2 M Global Theory Mum Two JRep cub  aa218f7acc35: P2 M Global Theory Mum Two JRep cub  aa218f7acc35
-- statement:
--   The P2 M Global Theory Mum Two JRep cub  aa218f7acc35 construction uses the P2 M Global Theory Mum Two JRep cub  aa218f7acc35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionMapWelldefinedAdditiveCharacters.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionMapWelldefinedAdditiveCharacters.lean#L72-L82

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Definitions.hex_45.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionMapWelldefinedAdditiveCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two
variable {R : Type} [CommRing R] [IsDomain R] {D₁ D₂ : DegPre R}
open FreeAbelianGroup
variable {T₀ : Over (Sp R)}

theorem P2M_GlobalTheory_Mum_Two_JRep_cub__aa218f7acc35 (x x' y : T₀ ⟶ D₁.P.A) :
    JRep (D₂ := D₂) (of (x * x' * y) - of (x * x') - of (x * y) - of (x' * y) + of x + of x' + of y - of 1, 0)
      fun _ ρ z J => th D₁ z (rl J) (ρ ≫ x) (ρ ≫ x') (ρ ≫ y) := by sorry

alias «GlobalTheory».«Mum».«Two».«JRep».«cub₁» := P2M_GlobalTheory_Mum_Two_JRep_cub__aa218f7acc35
