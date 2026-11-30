-- Prove2me | Theorems.hex_24.hex_54.Thm_GlobalTheory_HomFixUniv_fA_flat_isProjBy_universallyClosed
-- name    : GlobalTheory.HomFixUniv.fA_flat_isProjBy_universallyClosed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:09:43.20325+00:00
-- url     : https://prove2.me/theorems/2454df4d-c103-41a1-96af-c8fdabf528b6
-- title:
--   Hom Fix Univ: f A flat is Proj By universally Closed
-- statement:
--   The Hom Fix Univ construction uses the f A flat is Proj By universally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitTensorStructureMapFlatProjectiveUnivClosed.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitTensorStructureMapFlatProjectiveUnivClosed.lean#L30-L36

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_a9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitTensorStructureMapFlatProjectiveUnivClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv

theorem GlobalTheory.HomFixUniv.fA_flat_isProjBy_universallyClosed : ∀ (Rg : Type) [CommRing Rg] (A : Over (Sp Rg)) [GrpObj A] (L : LB A.left), IsAbelianScheme A → L.IsLB → RelAmple A L → Flat (GlobalTheory.HomFixUniv.fA A) ∧ GlobalTheory.AbLaw.IsProjBy (GlobalTheory.HomFixUniv.fA A) ∧ UniversallyClosed (GlobalTheory.HomFixUniv.fA A) := by sorry
