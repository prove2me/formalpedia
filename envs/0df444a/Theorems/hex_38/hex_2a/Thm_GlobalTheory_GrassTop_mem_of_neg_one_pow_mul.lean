-- Prove2me | Theorems.hex_38.hex_2a.Thm_GlobalTheory_GrassTop_mem_of_neg_one_pow_mul
-- name    : GlobalTheory.GrassTop.mem_of_neg_one_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:20:13.215803+00:00
-- url     : https://prove2.me/theorems/382aeae8-a8fd-5b75-a529-0bb22b228a30
-- title:
--   Grass Top: mem of neg one pow mul
-- statement:
--   The Grass Top construction uses the mem of neg one pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemGrassmannianRelationIdealSupMonomialSpan.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemGrassmannianRelationIdealSupMonomialSpan.lean#L23-L26

import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_16.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGrassmannianRelationIdealSupMonomialSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GrassTop

theorem GlobalTheory.GrassTop.mem_of_neg_one_pow_mul {I : Ideal (MvPolynomial (Bool × ℕ) ℝ)} {x : MvPolynomial (Bool × ℕ) ℝ}
    (n : ℕ) (h : C ((-1 : ℝ) ^ n) * x ∈ I) : x ∈ I := by sorry
