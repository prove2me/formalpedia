-- Prove2me | Theorems.hex_16.hex_e4.Thm_P2M_GlobalTheory_FlatClosed_sum_sym___mul_eq_zero_1defa47b0475
-- name    : P2M_GlobalTheory_FlatClosed_sum_sym___mul_eq_zero_1defa47b0475
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:02:17.733157+00:00
-- url     : https://prove2.me/theorems/16e4f8d0-a48a-50fb-a951-c66c0b37b40b
-- title:
--   P2 M Global Theory Flat Closed sum sym   mul eq zero 1defa47b0475: P2 M Global Theory Flat Closed sum sym   mul eq zero 1defa47b0475
-- statement:
--   The P2 M Global Theory Flat Closed sum sym   mul eq zero 1defa47b0475 construction uses the P2 M Global Theory Flat Closed sum sym   mul eq zero 1defa47b0475 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L20-L33

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl riem)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (hermMat eval₂ bas IsType Alt delAt dbarAt dz dzb coefwise)
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatClosed
variable {n : ℕ}

theorem P2M_GlobalTheory_FlatClosed_sum_sym___mul_eq_zero_1defa47b0475 {M : Type} [AddCommGroup M] [Module ℂ M] (y : Fin n → M) (K : Fin n → Fin n → ℂ)
    (hK : ∀ c b, K c b = K b c) :
    ∑ c, ∑ b, K c b • (ExteriorAlgebra.ι ℂ (y c) * ExteriorAlgebra.ι ℂ (y b)) = 0 := by sorry

alias «GlobalTheory».«FlatClosed».«sum_sym_ι_mul_eq_zero» := P2M_GlobalTheory_FlatClosed_sum_sym___mul_eq_zero_1defa47b0475
