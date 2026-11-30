-- Prove2me | Theorems.hex_22.hex_ec.Thm_NRR_EMP_augmentedAreaDeviation_zero_gives_equalArea
-- name    : NRR.EMP.augmentedAreaDeviation_zero_gives_equalArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:52.988581+00:00
-- url     : https://prove2.me/theorems/22ec3ae7-3fae-5e1e-b0ab-131615833ae9
-- title:
--   EMP: augmented Area Deviation zero gives equal Area
-- statement:
--   The EMP construction uses the augmented Area Deviation zero gives equal Area property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L241-L268
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L241-L268

import Mathlib
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
noncomputable section
open NRR Geometry RealInnerProductSpace
open NRR
open NRR.EMP
variable {n : Nat}

theorem NRR.EMP.augmentedAreaDeviation_zero_gives_equalArea
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : WeightE n)
    (hw : augmentedAreaDeviation K s hn hs w = 0) :
    IsEqualAreaWeight K s (normalizeWeight fun i => w i) := by sorry
