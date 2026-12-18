-- Prove2me | Theorems.hex_12.hex_d0.Thm_GlobalTheory_Poinc_Sep_Spz_injective_of_ker_le
-- name    : GlobalTheory.Poinc.Sep.Spz.injective_of_ker_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:48:14.442529+00:00
-- url     : https://prove2.me/theorems/12d0817d-ba38-540e-b207-ee0f45f7c2f6
-- title:
--   Spz: injective of ker le
-- statement:
--   The Spz construction uses the injective of ker le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemberLatticesIsoOfSpecialisingClosedPoints.lean#L40-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemberLatticesIsoOfSpecialisingClosedPoints.lean#L40-L61

import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
import Definitions.hex_d3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividingThetaConstantsGenerateIntegralTorsionLabStatement
import Definitions.hex_f3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveLabelHomLatticeModLevelThetaMember
import Definitions.hex_a0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricTorsionPointGenericFibreMemberHasLabel
import Definitions.hex_6c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadOfTrait
import Definitions.hex_b9.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusSpreadOverTraitSpecialisationStatement
import Definitions.hex_7c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSpreadLatticeMapSurjectiveStatement
import Definitions.hex_9c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSpreadLatticeMapCommutesEndomorphismsStatement
import Definitions.hex_38.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionSectionOfSpreadThroughLatticeMapStatement
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricTorsionPointOfLatticeCharacterStatement
import Definitions.hex_18.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionPointCharacterEqWeilPairingLabelStatement
import Definitions.hex_f0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemePullbackSemiAbelianOverNormalDomainStatement
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalNoetherianStalkFactorOfFieldPointStatement
import Definitions.hex_ca.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpPullbackUniformisingGroupSameGenericFibStatement
import Definitions.hex_d5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianEndExtendingAbelianSchemeEndStatement
import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberLatticesIsoOfSpecialisingClosedPoints
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Spz

theorem GlobalTheory.Poinc.Sep.Spz.injective_of_ker_le {X Y : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y]
    [Module.Free ℤ Y] (ρ : X →+ Y) (L : ℕ) (hL : 2 ≤ L) (h : ∀ x, ρ x = 0 → ∃ w, x = L • w) : Function.Injective ρ := by sorry
