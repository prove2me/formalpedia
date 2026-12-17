-- Prove2me | Theorems.hex_24.hex_a6.Thm_GlobalTheory_ConstLat_compl_det_ne_zero_of_isotropic
-- name    : GlobalTheory.ConstLat.compl_det_ne_zero_of_isotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:43:07.012049+00:00
-- url     : https://prove2.me/theorems/24a69334-a055-5ad5-b8e3-b3bc13297bd1
-- title:
--   Const Lat: compl det ne zero of isotropic
-- statement:
--   The Const Lat construction uses the compl det ne zero of isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplDetNeZeroOfIsotropic.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplDetNeZeroOfIsotropic.lean#L30-L53

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_2b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplDetNeZeroOfIsotropic
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat

theorem GlobalTheory.ConstLat.compl_det_ne_zero_of_isotropic {K : Type} [Field K] {g : ℕ}
    (U : Matrix (Fin (g + g)) (Fin g) K) (L : Matrix (Fin g) (Fin (g + g)) K)
    (J Ji : Matrix (Fin (g + g)) (Fin (g + g)) K) (hL : L * U = 1) (hJ : J * Ji = 1)
    (h0 : U.transpose * J * U = 0) : (GlobalTheory.ConstLat.compl U L Ji).det ≠ 0 := by sorry
