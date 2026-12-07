-- Prove2me | Theorems.hex_04.hex_d8.Thm_GlobalTheory_PDivGroup_TorsionTower_existsUnique_tangent
-- name    : GlobalTheory.PDivGroup.TorsionTower.existsUnique_tangent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:02:02.497968+00:00
-- url     : https://prove2.me/theorems/04d85ec2-57bf-5316-b4c5-26fbdd931b75
-- title:
--   Torsion Tower: exists Unique tangent
-- statement:
--   The Torsion Tower construction uses the exists Unique tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueTangent.lean#L30-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueTangent.lean#L30-L69

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_30.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSqZeroNaturalityStatement
import Definitions.hex_f1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSmulStatement
import Definitions.hex_90.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqZeroPointEqOfCotangentFormEqStatement
import Definitions.hex_bd.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSurjectiveOntoDualStatement
import Definitions.hex_50.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupScheStatement
import Definitions.hex_07.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCotangentFrameSmoothGroupSchemeStatement
import Definitions.hex_69.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityModuleStatement
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityLinearStatement
import Definitions.hex_75.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiInjectiveCriterionStatement
import Definitions.hex_07.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityFamilyStatement
import Definitions.hex_2c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityPairStatement
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentInverseLimitCompatibleStatement
import Definitions.hex_82.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (mulN)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PDiv

theorem GlobalTheory.PDivGroup.TorsionTower.existsUnique_tangent : ∀ (p : ℕ) (O : Type) [CommRing O]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (G : GlobalTheory.PDivGroup p O) (A : Over (Sp O))
    [GrpObj A] [Smooth A.hom] (t : G.TorsionTower A) (x : G.Lie), ∃! v : epsR O ⟶ A, t.LieCorr x v := by sorry
