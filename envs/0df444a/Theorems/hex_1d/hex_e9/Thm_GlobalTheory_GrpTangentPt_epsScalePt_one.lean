-- Prove2me | Theorems.hex_1d.hex_e9.Thm_GlobalTheory_GrpTangentPt_epsScalePt_one
-- name    : GlobalTheory.GrpTangentPt.epsScalePt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:35.703826+00:00
-- url     : https://prove2.me/theorems/1de91677-45f8-59d4-a868-d33ef08407b2
-- title:
--   Grp Tangent Pt: eps Scale Pt one
-- statement:
--   The Grp Tangent Pt construction uses the eps Scale Pt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpObjTangentVectorAddAtPoint.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpObjTangentVectorAddAtPoint.lean#L47-L53

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjTangentVectorAddAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.GrpTangentPt
variable {S : Scheme.{0}} {R' : Type} [CommRing R'] (x : Sp R' ⟶ S)

theorem GlobalTheory.GrpTangentPt.epsScalePt_one : epsScalePt x (1 : R') = 𝟙 _ := by sorry
