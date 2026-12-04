-- Prove2me | solution 1 for GlobalTheory.LogDR.ChartMem.wt_mul_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:13:15.882793+00:00
-- url     : https://prove2.me/submissions/e8faea17-6d26-42e4-8bf4-c2bfdfefd2d0

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_30.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDifferentialMulLogCoordinateWedgeStatement
import Definitions.hex_33.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemChartFormsIff
import Theorems.hex_35.hex_8b.Thm_GlobalTheory_LogDR_ChartMem_prod_wt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.ChartMem
variable {K : Type} [Field K]
namespace GlobalTheory.LogDR.ChartMem
theorem _root_.solution {n : ℕ} (x : Fin n → Kˣ) (J I : Finset (Fin n)) (i : Fin n) (hi : i ∉ I) :
    wt x J i * ∏ j ∈ I \ J, (x j : K) = ∏ j ∈ insert i I \ J, (x j : K) := by
  rw [← prod_wt, ← prod_wt, Finset.prod_insert hi]
end GlobalTheory.LogDR.ChartMem
