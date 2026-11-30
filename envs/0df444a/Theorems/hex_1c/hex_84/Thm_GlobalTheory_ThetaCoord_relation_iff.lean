-- Prove2me | Theorems.hex_1c.hex_84.Thm_GlobalTheory_ThetaCoord_relation_iff
-- name    : GlobalTheory.ThetaCoord.relation_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:06:10.532655+00:00
-- url     : https://prove2.me/theorems/1c84f1cb-69cd-5533-919e-6e391e5d815c
-- title:
--   Theta Coord: relation iff
-- statement:
--   The Theta Coord construction uses the relation iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L314-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L314-L321

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}

theorem GlobalTheory.ThetaCoord.relation_iff {R V V' I κ : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    (B : Module.Basis κ R V) (B' : Module.Basis κ R V') {t : I → V} {t' : I → V'} {u : I → Rˣ} {σ : I → κ}
    (h : ∀ a, t a = u a • B (σ a)) (h' : ∀ a, t' a = u a • B' (σ a)) (F : Finset I) (l : I → R) :
    ∑ a ∈ F, l a • t a = 0 ↔ ∑ a ∈ F, l a • t' a = 0 := by sorry
