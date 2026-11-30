-- Prove2me | Theorems.hex_1a.hex_35.Thm_GlobalTheory_Eis_Conv_val_uni
-- name    : GlobalTheory.Eis.Conv.val_uni
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:13:54.932431+00:00
-- url     : https://prove2.me/theorems/1a356901-2b9d-5632-a760-3f016645f2fe
-- title:
--   Conv: val uni
-- statement:
--   The Conv construction uses the val uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L20-L20

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)

theorem GlobalTheory.Eis.Conv.val_uni (S : Matrix n n A) : (uni e S).1 = (fromBlocks 1 S 0 1).submatrix e.symm e.symm := by sorry
