-- Prove2me | Theorems.hex_31.hex_b9.Thm_GlobalTheory_AbCoh_abelian_HO_field_any
-- name    : GlobalTheory.AbCoh.abelian_HO_field_any
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:39:05.00597+00:00
-- url     : https://prove2.me/theorems/31b9755d-676b-5b5a-8f54-d302464d38b4
-- title:
--   Ab Coh: abelian HO field any
-- statement:
--   The Ab Coh construction uses the abelian HO field any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyStructureSheafCohomologyAnyField.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyStructureSheafCohomologyAnyField.lean#L17-L30

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_07.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PreUMono
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyAbelianVarietyAlgClosedStatement
import Definitions.hex_0c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureH1RankDescendsFieldStatement
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveAxesDescendFieldStatement
import Definitions.hex_86.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePropertyDescendsFieldStatement
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsGrpPullbackOfIsPullbackStatement
import Definitions.hex_c0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyStructureSheafCohomologyAnyField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbCoh

theorem GlobalTheory.AbCoh.abelian_HO_field_any : ∀ (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A] (g : ℕ),
    IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → Module.Finite K (HO1 A.hom) ∧
      Module.finrank K (HO1 A.hom) = g ∧ WedgeO (OAff A.hom) ∧ NoPrimitiveStructureSheafH2 A ∧ AxesVanishingStructureSheafDegOne A := by sorry
