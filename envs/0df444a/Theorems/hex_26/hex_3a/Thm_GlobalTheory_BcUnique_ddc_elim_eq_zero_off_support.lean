-- Prove2me | Theorems.hex_26.hex_3a.Thm_GlobalTheory_BcUnique_ddc_elim_eq_zero_off_support
-- name    : GlobalTheory.BcUnique.ddc_elim_eq_zero_off_support
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:29:12.28986+00:00
-- url     : https://prove2.me/theorems/263aa622-954c-55e3-947c-e01e370f8a0a
-- title:
--   Bc Unique: ddc elim eq zero off support
-- statement:
--   The Bc Unique construction uses the ddc elim eq zero off support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcVanishesOffSupport.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcVanishesOffSupport.lean#L21-L43

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Definitions.hex_3f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcVanishesOffSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.ddc_elim_eq_zero_off_support : ∀ (M : Type) [TopologicalSpace M] (A : HolAtlas M 1) (φ : ℂ → ℝ),
    HasCompactSupport φ → ∀ x : (famAtlas A).Pt, x.pt.2 ∉ ((↑) : ℂ → OnePoint ℂ) '' tsupport φ →
      (famAtlas A).ddc ((famAtlas A).fn fun y => y.2.elim 0 φ) x = 0 := by sorry
