-- Prove2me | Theorems.hex_23.hex_36.Thm_P2M_GlobalTheory_UnifPreCompare_O__eq_ac73ca15039f
-- name    : P2M_GlobalTheory_UnifPreCompare_O__eq_ac73ca15039f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:09:09.764026+00:00
-- url     : https://prove2.me/theorems/23364a7c-7813-5a96-aa7d-acbdf654b6d2
-- title:
--   P2 M Global Theory Unif Pre Compare O  eq ac73ca15039f: P2 M Global Theory Unif Pre Compare O  eq ac73ca15039f
-- statement:
--   The P2 M Global Theory Unif Pre Compare O  eq ac73ca15039f construction uses the P2 M Global Theory Unif Pre Compare O  eq ac73ca15039f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LiftThreeOverMapComp.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LiftThreeOverMapComp.lean#L118-L121

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_SeparatedSymmetricModel
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
import Definitions.hex_73.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LiftThreeOverMapComp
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifPreCompare
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SeparatedSymmetricModel
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {e : ℕ}

theorem P2M_GlobalTheory_UnifPreCompare_O__eq_ac73ca15039f {g : GtCoord I D e G} {j : CanonicalRigidImages.GtIso D I e G} (h : g.q = j.q) (χ : D.X) :
    D.Oφ g.pG χ = CanonicalRigidImages.oφ D I e j.q χ := by sorry

alias «GlobalTheory».«UnifPreCompare».«Oφ_eq» := P2M_GlobalTheory_UnifPreCompare_O__eq_ac73ca15039f
