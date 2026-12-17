-- Prove2me | Theorems.hex_3f.hex_2a.Thm_GlobalTheory_BlockPoint_SymPrim_mem_span_of_isHomogeneous
-- name    : GlobalTheory.BlockPoint.SymPrim.mem_span_of_isHomogeneous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:42:02.049469+00:00
-- url     : https://prove2.me/theorems/3f2a2f9d-7575-5fc6-96f3-f88867839d2e
-- title:
--   Sym Prim: mem span of is Homogeneous
-- statement:
--   The Sym Prim construction uses the mem span of is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L102-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L102-L125

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_2c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneous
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
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.SymPrim
variable {κ : Type} [DecidableEq κ]

theorem GlobalTheory.BlockPoint.SymPrim.mem_span_of_isHomogeneous (x y : κ) {N : ℕ} {g : MvPolynomial κ ℝ} (hg : g.IsHomogeneous N) :
    g ∈ Submodule.span ℝ (gens x y N) := by sorry
