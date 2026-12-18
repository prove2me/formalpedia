-- Prove2me | Theorems.hex_20.hex_ec.Thm_GlobalTheory_PDiv_FrobKerOrder_add_pow_of_cast_eq_zero
-- name    : GlobalTheory.PDiv.FrobKerOrder.add_pow_of_cast_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:52:36.324719+00:00
-- url     : https://prove2.me/theorems/20eca2fd-4ca2-50af-9b31-39cf04b467c2
-- title:
--   Frob Ker Order: add pow of cast eq zero
-- statement:
--   The Frob Ker Order construction uses the add pow of cast eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankCotangentLeFinrankFrobeniusKernelQuoti.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankCotangentLeFinrankFrobeniusKernelQuoti.lean#L13-L15

import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AevalSurjectiveOfSpanCotangent
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra TensorProduct
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDiv.FrobKerOrder

theorem GlobalTheory.PDiv.FrobKerOrder.add_pow_of_cast_eq_zero {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    (h : (p : A) = 0) (x y : A) : (x + y) ^ p = x ^ p + y ^ p := by sorry
