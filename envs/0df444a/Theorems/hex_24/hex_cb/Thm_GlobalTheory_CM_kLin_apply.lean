-- Prove2me | Theorems.hex_24.hex_cb.Thm_GlobalTheory_CM_kLin_apply
-- name    : GlobalTheory.CM.kLin_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:27:09.227419+00:00
-- url     : https://prove2.me/theorems/24cb5044-1a1d-54a7-83d1-1f117a56180a
-- title:
--   CM: k Lin apply
-- statement:
--   The CM construction uses the k Lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsUniqueCmHermitianLatticeForm.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsUniqueCmHermitianLatticeForm.lean#L79-L79

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_f2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructureStatement
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CM.kLin_apply {H : Host E} (D : Datum H) (ε : ℤˣ) (x y : D.La) : kLin D ε x y = kFun D ε x y := by sorry
