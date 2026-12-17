-- Prove2me | Theorems.hex_3b.hex_5e.Thm_GlobalTheory_FlatClosed_dbar_sum_eq_zero
-- name    : GlobalTheory.FlatClosed.dbar_sum_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:06:44.719595+00:00
-- url     : https://prove2.me/theorems/3b5e0e6c-8898-56e2-ace9-fb9f371647c6
-- title:
--   Flat Closed: dbar sum eq zero
-- statement:
--   The Flat Closed construction uses the dbar sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L50-L64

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

theorem GlobalTheory.FlatClosed.dbar_sum_eq_zero (E : Fin n → Fin n → Fin n → ℂ) (hE : ∀ c a b, E c a b = E b a c) :
    ∑ c, dzb c * ∑ a, ∑ b, E c a b • (dz a * dzb b) = (0 : Alt n) := by sorry
