-- Prove2me | Theorems.hex_27.hex_97.Thm_GlobalTheory_NormEvalSubBound_norm_le_one_of_root
-- name    : GlobalTheory.NormEvalSubBound.norm_le_one_of_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:54:16.306792+00:00
-- url     : https://prove2.me/theorems/27971b9e-7312-42e5-86cd-72169a322d07
-- title:
--   Norm Eval Sub Bound: norm le one of root
-- statement:
--   The Norm Eval Sub Bound construction uses the norm le one of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormPowSubPowLe.lean#L36-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormPowSubPowLe.lean#L36-L59

import Mathlib
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormEvalSubBound
open Polynomial
variable {C : Type} [NormedField C] [IsUltrametricDist C]

theorem GlobalTheory.NormEvalSubBound.norm_le_one_of_root (Q : C[X]) (hm : Q.Monic) (hc : ∀ i, ‖Q.coeff i‖ ≤ 1) {a : C}
    (h : Q.eval a = 0) : ‖a‖ ≤ 1 := by sorry
