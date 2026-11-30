-- Prove2me | Theorems.hex_39.hex_fb.Thm_GroundTheory_Automorphic_ContragredientTranspose_sumForm_of_left
-- name    : GroundTheory.Automorphic.ContragredientTranspose.sumForm_of_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:28:57.866179+00:00
-- url     : https://prove2.me/theorems/39fb2295-85ae-4bc8-a71f-602458a04076
-- title:
--   Contragredient Transpose: sum Form of left
-- statement:
--   The Contragredient Transpose construction uses the sum Form of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ContragredientTranspose/MatrixSimilarity.lean#L281-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ContragredientTranspose/MatrixSimilarity.lean#L281-L288

import Mathlib
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Polynomial
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → F[X])
  (hq : ∀ i, q i ≠ 0)

theorem GroundTheory.Automorphic.ContragredientTranspose.sumForm_of_left (i : ι) (b : F[X] ⧸ F[X] ∙ q i) (y : CycSum q) :
    sumForm q hq (DirectSum.of (fun i => F[X] ⧸ F[X] ∙ q i) i b) y = ellQ (q i) (hq i) (b * y i) := by sorry
