-- Prove2me | Theorems.hex_43.hex_28.Thm_GlobalTheory_HermOpBound_norm_comb_sq_le
-- name    : GlobalTheory.HermOpBound.norm_comb_sq_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:00:46.727385+00:00
-- url     : https://prove2.me/theorems/43285dfb-787b-53f0-9624-463c96006c72
-- title:
--   Herm Op Bound: norm comb sq le
-- statement:
--   The Herm Op Bound construction uses the norm comb sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L31-L40

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound

theorem GlobalTheory.HermOpBound.norm_comb_sq_le {n : ℕ} (a b : Fin n) (s : ℂ) (hs : ‖s‖ = 1) :
    ‖(Pi.single a (1:ℂ) : Fin n → ℂ) + s • Pi.single b 1‖ ^ 2 ≤ 4 := by sorry
