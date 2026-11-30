-- Prove2me | Theorems.hex_26.hex_c7.Thm_GlobalTheory_TauTwist_IsScalarForm_refine_neg
-- name    : GlobalTheory.TauTwist.IsScalarForm.refine_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:15:24.893574+00:00
-- url     : https://prove2.me/theorems/26c7e0a2-2b77-517c-91cd-db90408a6a07
-- title:
--   Is Scalar Form: refine neg
-- statement:
--   The Is Scalar Form construction uses the refine neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsScalarFormTraceForm.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsScalarFormTraceForm.lean#L71-L72

import Mathlib
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_38.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsHomDivMulRefine
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable (O : Type) [CommRing O] [StarRing O] {X : Type} [AddCommGroup X] [Module O X] {U U' : Type} [CommGroup U]
  [CommGroup U']
variable {O}
open GlobalTheory.TauTwist.IsScalarForm
variable {t s : X → X → U} (ht : IsScalarForm O t)
include ht

theorem GlobalTheory.TauTwist.IsScalarForm.refine_neg (w : O) (a : X) : t (-a) (w • -a) = t a (w • a) := by sorry
