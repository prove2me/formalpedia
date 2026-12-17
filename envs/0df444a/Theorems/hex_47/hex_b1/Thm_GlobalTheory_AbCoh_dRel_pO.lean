-- Prove2me | Theorems.hex_47.hex_b1.Thm_GlobalTheory_AbCoh_dRel_pO
-- name    : GlobalTheory.AbCoh.dRel_pO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:22:19.936629+00:00
-- url     : https://prove2.me/theorems/47b16ccb-7481-503e-a2a9-567cb2a7a4c5
-- title:
--   Ab Coh: d Rel p O
-- statement:
--   The Ab Coh construction uses the d Rel p O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConnectionSumWedgeCurvatureAbelianScheme.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConnectionSumWedgeCurvatureAbelianScheme.lean#L21-L24

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_d6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjPullbackAxesCohomologyProjectionsStatement
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeOneFormFrameAndSquareStatement
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCurvatureClosednessRelationsAddStatement
import Definitions.hex_19.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCohomologyDerivativeRelationOfFrameStatement
import Definitions.hex_a0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyDerivativeRelationPairingWellDefinedStatement
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectionOfCohomologyDerivativeRelationStatement
import Definitions.hex_72.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyDerivativeRelationSemilinearPullbackStatement
import Definitions.hex_28.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveH1StructureAbelianStatement
import Definitions.hex_2a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectionSumWedgeCurvatureAbelianScheme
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbCoh

theorem GlobalTheory.AbCoh.dRel_pO {R : Type} [CommRing R] {Y A : Over (Sp R)} (f : Y ⟶ A) (x : HO1 A.hom) {n : ℕ}
    (y : Fin n → HO1 A.hom) (w : Fin n → GlobForm A.hom) (h : DRel (OAff A.hom) x y w) :
    DRel (OAff Y.hom) (pO1 f x) (fun k ↦ pO1 f (y k)) (fun k ↦ pF f (w k)) := by sorry
