-- Prove2me | Theorems.hex_2b.hex_e0.Thm_GlobalTheory_UnipKill_rk1_smul_right
-- name    : GlobalTheory.UnipKill.rk1_smul_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:49:11.369227+00:00
-- url     : https://prove2.me/theorems/2be00133-b9fd-5720-bdf7-ff2e28efe5f9
-- title:
--   Unip Kill: rk1 smul right
-- statement:
--   The Unip Kill construction uses the rk1 smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L102-L105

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

theorem GlobalTheory.UnipKill.rk1_smul_right (G : Matrix (Fin N) (Fin N) E) (c : E) (u v : Fin N → E) :
    rk1 G u (c • v) = cc c • rk1 G u v := by sorry
