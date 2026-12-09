-- Prove2me | Theorems.hex_3f.hex_e6.Thm_GlobalTheory_UnipKill_herm_sub_right
-- name    : GlobalTheory.UnipKill.herm_sub_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:18:02.515937+00:00
-- url     : https://prove2.me/theorems/3fe6058d-a735-52a0-b224-ae9a95f23908
-- title:
--   Unip Kill: herm sub right
-- statement:
--   The Unip Kill construction uses the herm sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L55-L56

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_65.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_sub_right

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

theorem GlobalTheory.UnipKill.herm_sub_right (x y y' : Fin N → E) : herm G x (y - y') = herm G x y - herm G x y' := by sorry
