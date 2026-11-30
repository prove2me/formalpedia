-- Prove2me | Theorems.hex_28.hex_78.Thm_GlobalTheory_TauTwist_unitAt_injective
-- name    : GlobalTheory.TauTwist.unitAt_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:15:51.626963+00:00
-- url     : https://prove2.me/theorems/2878a6b5-b30e-5a42-a328-b4e5bd32a7b1
-- title:
--   Tau Twist: unit At injective
-- statement:
--   The Tau Twist construction uses the unit At injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsScalarFormTraceForm.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsScalarFormTraceForm.lean#L96-L97

import Mathlib
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_38.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsHomDivMulRefine
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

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
variable {A A' : Type} [CommRing A] [CommRing A'] {X Y Y' Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K]
  [Fintype K']

theorem GlobalTheory.TauTwist.unitAt_injective {F : Type} [Field F] (y : Sp F) : Function.Injective (unitAt (𝟙 (Sp F)) y) := by sorry
