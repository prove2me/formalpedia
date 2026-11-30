-- Prove2me | Theorems.hex_42.hex_ca.Thm_P2M_GlobalTheory_T_exists_grpObj_isGrpPullback_of_isPullback__f8b8a8210f61
-- name    : P2M_GlobalTheory_T_exists_grpObj_isGrpPullback_of_isPullback__f8b8a8210f61
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:58:24.73494+00:00
-- url     : https://prove2.me/theorems/42ca2a2a-11fc-4bab-9724-080da178a506
-- title:
--   P2 M Global Theory T exists grp Obj is Grp Pullback of is Pullback  f8b8a8210f61: P2 M Global Theory T exists grp Obj is Grp Pullback of is Pullback  f8b8a8210f61
-- statement:
--   The P2 M Global Theory T exists grp Obj is Grp Pullback of is Pullback  f8b8a8210f61 construction uses the P2 M Global Theory T exists grp Obj is Grp Pullback of is Pullback  f8b8a8210f61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGrpObjIsGrpPullbackOfIsPullbackStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGrpObjIsGrpPullbackOfIsPullbackStatement.lean#L12-L13

import Mathlib
import Definitions.hex_bc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsGrpPullbackOfIsPullback
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_07.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PreUMono
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsGrpPullbackOfIsPullbackStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_grpObj_isGrpPullback_of_isPullback__f8b8a8210f61 : ∀ (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (A : Over (Sp R)) [GrpObj A] (X' : Scheme.{0}) (s' : X' ⟶ Sp R') (φ : X' ⟶ A.left), IsPullback φ s' A.hom (spMap σ) → ∃ _ : GrpObj (Over.mk s' : Over (Sp R')), IsGrpPullback (Over.mk s' : Over (Sp R')) A (spMap σ) φ ∧ (IsAbelianScheme A → IsAbelianScheme (Over.mk s' : Over (Sp R'))) ∧ ∀ g, SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g s' := by sorry

alias «GlobalTheory».«T».«exists_grpObj_isGrpPullback_of_isPullback'» := P2M_GlobalTheory_T_exists_grpObj_isGrpPullback_of_isPullback__f8b8a8210f61
