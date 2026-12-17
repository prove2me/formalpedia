-- Prove2me | Theorems.hex_10.hex_80.Thm_GlobalTheory_ConstLat_isUnit_det_compl
-- name    : GlobalTheory.ConstLat.isUnit_det_compl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:53:45.254954+00:00
-- url     : https://prove2.me/theorems/10807e2d-69a2-541f-88ee-486b5807904b
-- title:
--   Const Lat: is Unit det compl
-- statement:
--   The Const Lat construction uses the is Unit det compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplDetNeZeroOfIsotropic.lean#L55-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplDetNeZeroOfIsotropic.lean#L55-L67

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

theorem GlobalTheory.ConstLat.isUnit_det_compl {R : Type} [CommRing R] [IsLocalRing R] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) R)
    (L : Matrix (Fin g) (Fin (g + g)) R) (J Ji : Matrix (Fin (g + g)) (Fin (g + g)) R) (hL : L * U = 1)
    (hJ : J * Ji = 1) (h0 : ∀ i j, ¬ IsUnit ((U.transpose * J * U) i j)) :
    IsUnit (GlobalTheory.ConstLat.compl U L Ji).det := by sorry
