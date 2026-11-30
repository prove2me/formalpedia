-- Prove2me | Theorems.hex_28.hex_26.Thm_GlobalTheory_SUCong_LevMem_intM_mul
-- name    : GlobalTheory.SUCong.LevMem.intM_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:08:07.316136+00:00
-- url     : https://prove2.me/theorems/282686e6-a48d-545d-8519-7911cae579e2
-- title:
--   Lev Mem: int M mul
-- statement:
--   The Lev Mem construction uses the int M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapMemSkewTrace.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapMemSkewTrace.lean#L9-L11

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.LevMem
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.SUCong.LevMem.intM_mul (S : Subring A) {M N : Matrix n n A} (hM : ∀ i j, M i j ∈ S)
    (hN : ∀ i j, N i j ∈ S) : ∀ i j, (M * N) i j ∈ S := by sorry
