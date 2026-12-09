-- Prove2me | solution 1 for GlobalTheory.UnipKill.cc_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T07:25:22.283345+00:00
-- url     : https://prove2.me/submissions/60e05794-1698-4e8c-a770-71795ca85ec5

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem solution : cc (2 : E) = 2 := by
  unfold cc
  exact map_ofNat (IsCMField.complexConj E) 2
