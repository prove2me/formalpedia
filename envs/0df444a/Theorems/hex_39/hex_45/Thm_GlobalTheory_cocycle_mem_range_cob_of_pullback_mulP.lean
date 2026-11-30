-- Prove2me | Theorems.hex_39.hex_45.Thm_GlobalTheory_cocycle_mem_range_cob_of_pullback_mulP
-- name    : GlobalTheory.cocycle_mem_range_cob_of_pullback_mulP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T02:53:45.883511+00:00
-- url     : https://prove2.me/theorems/3945f793-c207-5790-83db-79f59a5836c6
-- title:
--   Global Theory: cocycle mem range cob of pullback mul P
-- statement:
--   The Global Theory construction uses the cocycle mem range cob of pullback mul P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivCocycleMemRangeCobOfPullbackMulP.lean#L64-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivCocycleMemRangeCobOfPullbackMulP.lean#L64-L113

import Mathlib
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulPEqOfTranslInvariant
import Definitions.hex_4f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivCocycleMemRangeCobOfPullbackMulP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Coalgebra Bialgebra CategoryTheory WithConv GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory
open TensorProduct Coalgebra Bialgebra CategoryTheory WithConv
set_option autoImplicit false

theorem GlobalTheory.cocycle_mem_range_cob_of_pullback_mulP :
    ∀ {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (G : _root_.GlobalTheory.PDivGroup p R)
      (c : G.cocycles) (B : G.funs),
        G.cob B = _root_.GlobalTheory.PDivGroup.cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c → B.1 1 = 0 →
        c ∈ LinearMap.range G.cob := by sorry
