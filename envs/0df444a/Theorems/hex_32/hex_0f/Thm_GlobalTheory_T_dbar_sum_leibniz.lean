-- Prove2me | Theorems.hex_32.hex_0f.Thm_GlobalTheory_T_dbar_sum_leibniz
-- name    : GlobalTheory.T.dbar_sum_leibniz
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:22:35.28982+00:00
-- url     : https://prove2.me/theorems/320f3a96-775a-53bd-bc2f-454af0d7447c
-- title:
--   T: dbar sum leibniz
-- statement:
--   The T construction uses the dbar sum leibniz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarSumLeibnizStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarSumLeibnizStatement.lean#L11-L12

import Mathlib
import Definitions.hex_0d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibniz
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_5c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibnizStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dbar_sum_leibniz : ∀ {n : ℕ} {ι : Type} [Fintype ι] {c : ι → V n → ℂ} {F : ι → V n → Alt n} {v : V n}, (∀ i, DifferentiableAt ℝ (c i) v) → (∀ i S, DifferentiableAt ℝ (fun x => (bas n).repr (F i x) S) v) → dbarAt (fun x => ∑ i, c i x • F i x) v = ∑ i, ((∑ a, GlobalTheory.dbar (c i) v (coordVec a) • dzb a) * F i v + c i v • dbarAt (F i) v) := by sorry
