-- Prove2me | Theorems.hex_19.hex_d1.Thm_GlobalTheory_KeyEven_LocPf_isLieBasis_cast
-- name    : GlobalTheory.KeyEven.LocPf.isLieBasis_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:03:04.658155+00:00
-- url     : https://prove2.me/theorems/19d1ff02-d8b1-5590-905b-609355214bce
-- title:
--   Loc Pf: is Lie Basis cast
-- statement:
--   The Loc Pf construction uses the is Lie Basis cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyFormulaUnitOverNormalBaseOfFamilyUnitOfTraits.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyFormulaUnitOverNormalBaseOfFamilyUnitOfTraits.lean#L22-L25

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_72.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInCompleteDVRsFiniteResidueStatement
import Definitions.hex_32.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumAbelianLocusPointStatement
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyDatumFibreOfComposableBaseChangeStatement
import Definitions.hex_16.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyDatumPullbackBaseChangeLieBasisStatement
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_7f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaUnitOverNormalBaseOfFamilyUnitOfTraits
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.KeyEven GlobalTheory.KeyEven.LocPf

theorem GlobalTheory.KeyEven.LocPf.isLieBasis_cast {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {m n : ℕ} (h : m = n)
    (y : Fin n → (epsR R ⟶ G)) (hy : IsLieBasis y) : IsLieBasis (fun i : Fin m => y (i.cast h)) := by sorry
