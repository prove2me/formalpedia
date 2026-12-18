-- Prove2me | Theorems.hex_1a.hex_e8.Thm_GlobalTheory_TorRigid_commGroup_fourfold_cancellation
-- name    : GlobalTheory.TorRigid.commGroup_fourfold_cancellation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:55:58.180146+00:00
-- url     : https://prove2.me/theorems/1ae8e0d9-3060-59f8-9054-e5f51f8ae8c8
-- title:
--   Tor Rigid: comm Group fourfold cancellation
-- statement:
--   The Tor Rigid construction uses the comm Group fourfold cancellation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusRigiditySndEqZeroCanonicalChart.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusRigiditySndEqZeroCanonicalChart.lean#L21-L26

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_e2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyPeriodsInCoordinatesStatement
import Definitions.hex_81.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRigidOfBase
import Definitions.hex_8e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfGrpPullbackStatement
import Definitions.hex_bb.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIdentificationsAgreeConstantTangentStatement
import Definitions.hex_42.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseIdentityAlongMorphismStatement
import Definitions.hex_29.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantUnitPulledBackBundleAutomorphismStatement
import Definitions.hex_dc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRigiditySndEqZeroCanonicalChart
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_5a.hex_59.Thm_ReciprocityTheory_PGsh_b4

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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorRigid
open GlobalTheory.RigChart GlobalTheory.ToricData

theorem GlobalTheory.TorRigid.commGroup_fourfold_cancellation {G : Type*} [CommGroup G] (a1 a2 a3 a4 b1 b2 b3 b4 U V : G) :
    a1 * a2⁻¹ * a3⁻¹ * a4 * V = ((b1⁻¹ * (U * a1)) * (b2⁻¹ * (U * a2))⁻¹ * (b3⁻¹ * (U * a3))⁻¹ * (b4⁻¹ * (U * a4))) *
      (b1 * b2⁻¹ * b3⁻¹ * b4 * V) := by sorry
