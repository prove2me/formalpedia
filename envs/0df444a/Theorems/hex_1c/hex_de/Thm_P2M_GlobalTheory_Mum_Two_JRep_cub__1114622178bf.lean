-- Prove2me | Theorems.hex_1c.hex_de.Thm_P2M_GlobalTheory_Mum_Two_JRep_cub__1114622178bf
-- name    : P2M_GlobalTheory_Mum_Two_JRep_cub__1114622178bf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:49:55.022353+00:00
-- url     : https://prove2.me/theorems/1cde1131-c6c2-5039-be2c-7228f8fe560b
-- title:
--   P2 M Global Theory Mum Two JRep cub  1114622178bf: P2 M Global Theory Mum Two JRep cub  1114622178bf
-- statement:
--   The P2 M Global Theory Mum Two JRep cub  1114622178bf construction uses the P2 M Global Theory Mum Two JRep cub  1114622178bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionMapWelldefinedAdditiveCharacters.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionMapWelldefinedAdditiveCharacters.lean#L84-L94

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Definitions.hex_45.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionMapWelldefinedAdditiveCharacters
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_ZH_CrdIso_rr
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr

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

theorem P2M_GlobalTheory_Mum_Two_JRep_cub__1114622178bf (x x' y : T₀ ⟶ D₂.P.A) :
    JRep (D₁ := D₁) (0, of (x * x' * y) - of (x * x') - of (x * y) - of (x' * y) + of x + of x' + of y - of 1)
      fun _ ρ z J => th D₂ z (rr J) (ρ ≫ x) (ρ ≫ x') (ρ ≫ y) := by sorry

alias «GlobalTheory».«Mum».«Two».«JRep».«cub₂» := P2M_GlobalTheory_Mum_Two_JRep_cub__1114622178bf
