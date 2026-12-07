-- Prove2me | Theorems.hex_25.hex_b0.Thm_GlobalTheory_PullCoefDiff_repr_mul_eq_sum
-- name    : GlobalTheory.PullCoefDiff.repr_mul_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:19:07.549865+00:00
-- url     : https://prove2.me/theorems/25b00664-c6f2-5c12-a432-598273d9e441
-- title:
--   Pull Coef Diff: repr mul eq sum
-- statement:
--   The Pull Coef Diff construction uses the repr mul eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtPullbackForm.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtPullbackForm.lean#L15-L20

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtPullbackForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
open GlobalTheory GlobalTheory.PullCoefDiff

theorem GlobalTheory.PullCoefDiff.repr_mul_eq_sum {n : ℕ} (x y : Alt n) (S : Finset (Fin (n + n))) :
    (bas n).repr (x * y) S =
      ∑ A, ∑ B, (bas n).repr x A * (bas n).repr y B * (bas n).repr (bas n A * bas n B) S := by sorry
