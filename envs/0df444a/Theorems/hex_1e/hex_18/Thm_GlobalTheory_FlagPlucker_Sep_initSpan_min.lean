-- Prove2me | Theorems.hex_1e.hex_18.Thm_GlobalTheory_FlagPlucker_Sep_initSpan_min
-- name    : GlobalTheory.FlagPlucker.Sep.initSpan_min
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:13:22.322694+00:00
-- url     : https://prove2.me/theorems/1e18ce86-b698-53d5-9c6c-a9b8dd9259d3
-- title:
--   Sep: init Span min
-- statement:
--   The Sep construction uses the init Span min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieFlagEqOfPluckerPointsEqFieldPoints.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieFlagEqOfPluckerPointsEqFieldPoints.lean#L12-L17

import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLBOfFiniteFibres
import Definitions.hex_ef.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmersedByOfLocalCoords
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFlagEqOfPluckerPointsEqFieldPoints
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagPlucker
open GlobalTheory GlobalTheory.FlagPlucker GlobalTheory.FlagPlucker.Sep

theorem GlobalTheory.FlagPlucker.Sep.initSpan_min {S N : Type} [CommRing S] [AddCommGroup N] [Module S N] {d : ℕ} (v : Fin d → N) (i : ℕ) :
    initSpan S v i = initSpan S v (min i d) := by sorry
