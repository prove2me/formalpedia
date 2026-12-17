-- Prove2me | Theorems.hex_0c.hex_e4.Thm_GlobalTheory_WholeFlag_Glue_cramerTri_diag
-- name    : GlobalTheory.WholeFlag.Glue.cramerTri_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:13:52.328286+00:00
-- url     : https://prove2.me/theorems/0ce4a035-7325-564c-9534-53668d8fe3e4
-- title:
--   Glue: cramer Tri diag
-- statement:
--   The Glue construction uses the cramer Tri diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L61-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L61-L82

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
variable {K : Type} [Field K] {g : ℕ}

theorem GlobalTheory.WholeFlag.Glue.cramerTri_diag (H : Matrix (Fin (g + g)) (Fin g) K) (σ : ∀ k : ℕ, Fin k → Fin (g + g)) (k : Fin g) :
    cramerTri H σ k k = minorAt H k k.2.le (σ k) / minorAt H ((k : ℕ) + 1) k.2 (σ ((k : ℕ) + 1)) := by sorry
