-- Prove2me | Theorems.hex_27.hex_0a.Thm_GlobalTheory_UCanon_BaseSch_spMap_injective
-- name    : GlobalTheory.UCanon.BaseSch.spMap_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:52:05.774898+00:00
-- url     : https://prove2.me/theorems/270a5145-98ba-57c8-b79f-ae89b7ad90f5
-- title:
--   Base Sch: sp Map injective
-- statement:
--   The Base Sch construction uses the sp Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseSchOfHomScheme.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseSchOfHomScheme.lean#L20-L23

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShimuraObjectPullbackCompCancel
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypePreimageFromSpecStalk
import Definitions.hex_b0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseSchOfHomScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UCanon GlobalTheory.UCanon.BaseSch

theorem GlobalTheory.UCanon.BaseSch.spMap_injective {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spMap f = spMap g) :
    f = g := by sorry
