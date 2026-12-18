-- Prove2me | Theorems.hex_39.hex_83.Thm_GlobalTheory_AltLift_altLagr
-- name    : GlobalTheory.AltLift.altLagr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:45:23.73953+00:00
-- url     : https://prove2.me/theorems/398337ec-f591-557c-bed1-d0fb712a3897
-- title:
--   Alt Lift: alt Lagr
-- statement:
--   The Alt Lift construction uses the alt Lagr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAbelianSchemeLiftWithPrincipalLineBundle.lean#L33-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAbelianSchemeLiftWithPrincipalLineBundle.lean#L33-L177

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_1e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSmulTopOfForallMem
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_d0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalOfFreeHodgeBaseChangeRigid
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineSmoothLiftOfRelations
import Definitions.hex_52.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDualCrystalOfDualAbelianScheme
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionOfCharZero
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeUnobstructedSquareZeroAffineStatement
import Definitions.hex_9f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualAbelianSchemeExistsBidualityStatement
import Definitions.hex_27.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructureStatement
import Definitions.hex_3e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamLocallyFreeHodgeDegeneratesStatement
import Definitions.hex_25.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityAbelianSchemeStatement
import Definitions.hex_7d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeHomLiftingNilpotentDividedPowersStatement
import Definitions.hex_50.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeLiftWithPrincipalLineBundle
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AbDual
open GlobalTheory GlobalTheory.AltLift

theorem GlobalTheory.AltLift.altLagr : ∀ (R : Type) [CommRing R] (I : Ideal R) (D : Type) [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D] (φ : D →ₗ[R] D →ₗ[R] R), I ^ 2 = ⊥ → (∀ x, φ x x = 0) → (∀ l : D →ₗ[R] R, ∃ z, ∀ x, l x - φ x z ∈ I) → ∀ F N : Submodule R D, IsCompl F N → (∀ x ∈ F, ∀ y ∈ F, φ x y ∈ I) → ∃ E N' : Submodule R D, IsCompl E N' ∧ (∀ x ∈ E, ∀ y ∈ E, φ x y = 0) ∧ E ⊔ I • (⊤ : Submodule R D) = F ⊔ I • (⊤ : Submodule R D) := by sorry
