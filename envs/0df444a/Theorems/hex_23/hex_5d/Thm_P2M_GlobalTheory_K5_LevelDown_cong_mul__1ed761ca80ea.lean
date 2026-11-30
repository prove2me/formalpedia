-- Prove2me | Theorems.hex_23.hex_5d.Thm_P2M_GlobalTheory_K5_LevelDown_cong_mul__1ed761ca80ea
-- name    : P2M_GlobalTheory_K5_LevelDown_cong_mul__1ed761ca80ea
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:34:34.401835+00:00
-- url     : https://prove2.me/theorems/235d340d-8e92-59b0-8b19-f1c6a7a4936d
-- title:
--   P2 M Global Theory K5 Level Down cong mul  1ed761ca80ea: P2 M Global Theory K5 Level Down cong mul  1ed761ca80ea
-- statement:
--   The P2 M Global Theory K5 Level Down cong mul  1ed761ca80ea construction uses the P2 M Global Theory K5 Level Down cong mul  1ed761ca80ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupKummerDlogModPrimePowLevelL.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupKummerDlogModPrimePowLevelL.lean#L87-L91

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HodgeTateCupKummerClassesEqDlogDeterminantStatement
import Definitions.hex_14.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerDlogModPrimePowLevelL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.LevelDown
open Polynomial GlobalTheory.K5 GlobalTheory.K5.Basic
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem P2M_GlobalTheory_K5_LevelDown_cong_mul__1ed761ca80ea {k : ℕ} {x y x' y' : Ω} (h : Cong p k x y) (h' : Cong p k x' y')
    (hx' : IsInt p x') (hy : IsInt p y) : Cong p k (x * x') (y * y') := by sorry

alias «GlobalTheory».«K5».«LevelDown».«cong_mul'» := P2M_GlobalTheory_K5_LevelDown_cong_mul__1ed761ca80ea
