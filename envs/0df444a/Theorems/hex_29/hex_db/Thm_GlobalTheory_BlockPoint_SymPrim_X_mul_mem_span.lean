-- Prove2me | Theorems.hex_29.hex_db.Thm_GlobalTheory_BlockPoint_SymPrim_X_mul_mem_span
-- name    : GlobalTheory.BlockPoint.SymPrim.X_mul_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:36:51.059997+00:00
-- url     : https://prove2.me/theorems/29db631b-0c2d-52a7-a7c3-e5f59d81fbfa
-- title:
--   Sym Prim: X mul mem span
-- statement:
--   The Sym Prim construction uses the X mul mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L71-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L71-L100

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

theorem GlobalTheory.BlockPoint.SymPrim.X_mul_mem_span (x y : κ) (N : ℕ) (z : κ) {p : MvPolynomial κ ℝ}
    (hp : p ∈ Submodule.span ℝ (gens x y N)) : X z * p ∈ Submodule.span ℝ (gens x y (N + 1)) := by sorry
