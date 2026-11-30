-- Prove2me | Theorems.hex_02.hex_fc.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_one_eq
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.one_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:43.099976+00:00
-- url     : https://prove2.me/theorems/02fc8c58-1d3b-4aac-b0b3-cb0e6a438e30
-- title:
--   Alexander Whitney Cup Pullback Naturality: one eq
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L108-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L108-L115

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
variable (hE : LeafEvPull)
include hE

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.one_eq (hX : LeafOneEx) (hU : LeafOneUniq) {q : ℕ} [NeZero q] {E : Spc} (h : Inv q E)
    (α : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 0)) 0) (hα : OneProp q E α) : one q E = CohomologyClass.mk α := by sorry
