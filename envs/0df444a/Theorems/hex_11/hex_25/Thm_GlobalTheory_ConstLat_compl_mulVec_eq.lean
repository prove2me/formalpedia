-- Prove2me | Theorems.hex_11.hex_25.Thm_GlobalTheory_ConstLat_compl_mulVec_eq
-- name    : GlobalTheory.ConstLat.compl_mulVec_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:58:46.105084+00:00
-- url     : https://prove2.me/theorems/112512b0-0cd0-5f18-af4d-fd8fa25fee32
-- title:
--   Const Lat: compl mul Vec eq
-- statement:
--   The Const Lat construction uses the compl mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplDetNeZeroOfIsotropic.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplDetNeZeroOfIsotropic.lean#L18-L28

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_2b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplDetNeZeroOfIsotropic
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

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

theorem GlobalTheory.ConstLat.compl_mulVec_eq {R : Type} [CommRing R] {g : ℕ}
    (U : Matrix (Fin (g + g)) (Fin g) R) (L : Matrix (Fin g) (Fin (g + g)) R)
    (Ji : Matrix (Fin (g + g)) (Fin (g + g)) R) (x : Fin (g + g) → R) :
    (GlobalTheory.ConstLat.compl U L Ji).mulVec x = U.mulVec (fun l => x (Fin.castAdd g l)) +
      (Ji * L.transpose).mulVec (fun l => x (Fin.natAdd g l.rev)) := by sorry
