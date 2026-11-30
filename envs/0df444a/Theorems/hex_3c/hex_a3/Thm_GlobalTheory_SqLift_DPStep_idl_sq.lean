-- Prove2me | Theorems.hex_3c.hex_a3.Thm_GlobalTheory_SqLift_DPStep_idl_sq
-- name    : GlobalTheory.SqLift.DPStep.idl_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:08:58.341136+00:00
-- url     : https://prove2.me/theorems/3ca3597e-6d9c-50e4-91d5-914f57e8dd28
-- title:
--   DPStep: idl sq
-- statement:
--   The DPStep construction uses the idl sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsStepNilExp.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsStepNilExp.lean#L94-L98

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_bd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStepNilExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SqLift GlobalTheory.SqLift.DPStep
variable {R : Type} [CommRing R] {I : Ideal R}

theorem GlobalTheory.SqLift.DPStep.idl_sq (κ : DividedPowers I) {N : ℕ} (hN : NilExp κ (N + 2)) : idl κ (N + 1) ^ 2 = 0 := by sorry
