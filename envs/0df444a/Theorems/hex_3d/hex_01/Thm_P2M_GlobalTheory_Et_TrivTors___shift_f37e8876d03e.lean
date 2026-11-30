-- Prove2me | Theorems.hex_3d.hex_01.Thm_P2M_GlobalTheory_Et_TrivTors___shift_f37e8876d03e
-- name    : P2M_GlobalTheory_Et_TrivTors___shift_f37e8876d03e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:27:52.022254+00:00
-- url     : https://prove2.me/theorems/3d012f81-8fce-4a94-888b-c84c40933356
-- title:
--   P2 M Global Theory Et Triv Tors   shift f37e8876d03e: P2 M Global Theory Et Triv Tors   shift f37e8876d03e
-- statement:
--   The P2 M Global Theory Et Triv Tors   shift f37e8876d03e construction uses the P2 M Global Theory Et Triv Tors   shift f37e8876d03e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftZero.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftZero.lean#L23-L25

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors
variable {n : ℕ} {V : Scheme.{0}}

theorem P2M_GlobalTheory_Et_TrivTors___shift_f37e8876d03e (k h : ZMod n) :
    Sigma.ι (fun _ : ZMod n => V) h ≫ shift n V k = Sigma.ι (fun _ : ZMod n => V) (h + k) := by sorry

alias «GlobalTheory».«Et».«TrivTors».«ι_shift» := P2M_GlobalTheory_Et_TrivTors___shift_f37e8876d03e
