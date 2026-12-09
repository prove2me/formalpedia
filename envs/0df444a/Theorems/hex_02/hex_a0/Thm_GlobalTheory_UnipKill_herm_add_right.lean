-- Prove2me | Theorems.hex_02.hex_a0.Thm_GlobalTheory_UnipKill_herm_add_right
-- name    : GlobalTheory.UnipKill.herm_add_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:17:30.580525+00:00
-- url     : https://prove2.me/theorems/02a0b881-87fa-592d-850e-ae70a20851c4
-- title:
--   Unip Kill: herm add right
-- statement:
--   The Unip Kill construction uses the herm add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L35-L36

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_HermModel_herm_add_right
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SelfCube_herm_add_right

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

theorem GlobalTheory.UnipKill.herm_add_right (x y y' : Fin N → E) : herm G x (y + y') = herm G x y + herm G x y' := by sorry
