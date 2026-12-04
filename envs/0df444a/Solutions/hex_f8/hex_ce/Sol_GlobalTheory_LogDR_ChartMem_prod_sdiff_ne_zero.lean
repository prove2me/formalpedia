-- Prove2me | solution 1 for GlobalTheory.LogDR.ChartMem.prod_sdiff_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:53:14.829913+00:00
-- url     : https://prove2.me/submissions/28d8c4da-ee20-411f-a7e2-a78c936c6263

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_30.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDifferentialMulLogCoordinateWedgeStatement
import Definitions.hex_33.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemChartFormsIff
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero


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
theorem _root_.solution {n : ℕ} (x : Fin n → Kˣ) (J I : Finset (Fin n)) :
    ∏ j ∈ I \ J, (x j : K) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => Units.ne_zero _
end GlobalTheory.LogDR.ChartMem
