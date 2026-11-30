-- Prove2me | Theorems.hex_33.hex_b2.Thm_V7_Stage5AboveTwoLowerS5F_piece_eq_global
-- name    : V7.Stage5AboveTwoLowerS5F.piece_eq_global
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T18:57:56.681238+00:00
-- url     : https://prove2.me/theorems/33b225ea-e07d-4470-94c2-248bca9d367d
-- title:
--   Stage5 Above Two Lower S5 F: piece eq global
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the piece eq global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletionData.lean#L8-L27
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletionData.lean#L8-L27

import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.piece_eq_global (P : PrefixParameters p d T) (t i : ℕ) (hit : i ≤ t)
    (x : Point d) :
    piece P (prefixState P t) t i x =
      xi P i * x (sigma P i) - (i : ℝ) * P.delta := by sorry
