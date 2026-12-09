-- Prove2me | solution 1 for GlobalTheory.UnipKill.herm_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T07:25:27.95502+00:00
-- url     : https://prove2.me/submissions/e25e7c4a-9f6f-4b6c-8a28-fab2c9d2e4f4

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_47.hex_97.Thm_GlobalTheory_HermModel_herm_zero_right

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
variable (G : Matrix (Fin N) (Fin N) E)
theorem solution (x : Fin N → E) : herm G x 0 = 0 := by
  unfold herm cc
  simp
