-- Prove2me | Theorems.hex_04.hex_af.Thm_GlobalTheory_UPoinc_LocSpread_exists_affine_isUnit
-- name    : GlobalTheory.UPoinc.LocSpread.exists_affine_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:05:29.685127+00:00
-- url     : https://prove2.me/theorems/04afef85-a1ac-5ee2-9f3f-69208a66c901
-- title:
--   Loc Spread: exists affine is Unit
-- statement:
--   The Loc Spread construction uses the exists affine is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitIntCastStalkIff.lean#L208-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitIntCastStalkIff.lean#L208-L214

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_ZH_RatModel_ringOn_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.LocSpread
set_option backward.isDefEq.respectTransparency false
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {w : M.Z}

theorem GlobalTheory.UPoinc.LocSpread.exists_affine_isUnit {V : M.Z.Opens} (hwV : w ∈ V) (h : ratHull (M.ringOn V) ≤ M.O w) {a : ratHull (M.ringOn V)}
    (ha : IsUnit ((Subalgebra.inclusion h).toRingHom a)) :
    ∃ (U : M.Z.Opens) (hle : U ≤ V), IsAffineOpen U ∧ w ∈ U ∧
      IsUnit ((Subalgebra.inclusion (ratHull_mono (RatModel.ringOn_anti (M := M) hle))).toRingHom a) := by sorry
