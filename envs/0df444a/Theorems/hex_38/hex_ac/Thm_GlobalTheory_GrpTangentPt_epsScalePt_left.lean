-- Prove2me | Theorems.hex_38.hex_ac.Thm_GlobalTheory_GrpTangentPt_epsScalePt_left
-- name    : GlobalTheory.GrpTangentPt.epsScalePt_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:38:11.857075+00:00
-- url     : https://prove2.me/theorems/38ac9030-dd3a-4740-b4ec-dedf40912801
-- title:
--   Grp Tangent Pt: eps Scale Pt left
-- statement:
--   The Grp Tangent Pt construction uses the eps Scale Pt left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpObjTangentVectorAddAtPoint.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpObjTangentVectorAddAtPoint.lean#L37-L37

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

theorem GlobalTheory.GrpTangentPt.epsScalePt_left (c : R') : (epsScalePt x c).left = spMap (epsScaleR c) := by sorry
