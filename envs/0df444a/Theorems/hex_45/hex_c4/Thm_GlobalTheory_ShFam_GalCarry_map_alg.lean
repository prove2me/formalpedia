-- Prove2me | Theorems.hex_45.hex_c4.Thm_GlobalTheory_ShFam_GalCarry_map_alg
-- name    : GlobalTheory.ShFam.GalCarry.map_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:14:39.417848+00:00
-- url     : https://prove2.me/theorems/45c4a1c6-14cd-5c97-a219-1ec008b31329
-- title:
--   Gal Carry: map alg
-- statement:
--   The Gal Carry construction uses the map alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L42-L57

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
attribute [local instance] Over.cartesianMonoidalCategory
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y Y' : Var F}
omit [NumberField F]

theorem GlobalTheory.ShFam.GalCarry.map_alg {f : Y.X ⟶ Y'.X} {ψ : Y'.Fn →+* Y.Fn} (h : genericPt Y ≫ f = spMap ψ ≫ genericPt Y') (y : Y.X)
    (z : Y'.X.presheaf.stalk (f y)) : ψ (algebraMap (Y'.X.presheaf.stalk (f y)) Y'.X.functionField z) =
      algebraMap (Y.X.presheaf.stalk y) Y.X.functionField ((f.stalkMap y).hom z) := by sorry
