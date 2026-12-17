-- Prove2me | solution 1 for GlobalTheory.GLPath.mapMatrix_line_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:09:59.252646+00:00
-- url     : https://prove2.me/submissions/bf93fb09-d10d-48a0-a704-2d3f19b64ade

import Mathlib
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_e1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMatrixUnitsIrreducible
import Theorems.hex_66.hex_8f.Thm_GlobalTheory_GLPath_eval_line_zero
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLPath
open Polynomial
namespace GlobalTheory.GLPath
theorem _root_.solution {L : Type} [Field L] {m : ℕ} (A : Matrix (Fin m) (Fin m) L) :
    (evalRingHom (0 : L)).mapMatrix (line A) = 1 := by
  ext i j; exact eval_line_zero A i j
end GlobalTheory.GLPath
