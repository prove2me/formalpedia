-- Prove2me | Theorems.hex_1a.hex_d3.Thm_GlobalTheory_UnipotentWeights_diag_mul_transvection
-- name    : GlobalTheory.UnipotentWeights.diag_mul_transvection
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:19:55.912207+00:00
-- url     : https://prove2.me/theorems/1ad3bd32-7867-4d3a-83a9-aa9cba9011a5
-- title:
--   Unipotent Weights: diag mul transvection
-- statement:
--   The Unipotent Weights construction uses the diag mul transvection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TransvectionWeightVecExpansion.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TransvectionWeightVecExpansion.lean#L13-L24

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_34.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialRepTransvectionEntries
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransvectionWeightVecExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.UnipotentWeights

theorem GlobalTheory.UnipotentWeights.diag_mul_transvection {n : ℕ} {i j : Fin n} (h : i ≠ j) (d : Fin n → ℂ) (hd : ∀ l, d l ≠ 0) (s : ℂ) :
    diagonal d * transvection i j s = transvection i j (s * d i / d j) * diagonal d := by sorry
