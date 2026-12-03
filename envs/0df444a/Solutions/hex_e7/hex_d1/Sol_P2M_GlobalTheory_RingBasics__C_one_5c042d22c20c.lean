-- Prove2me | solution 1 for P2M_GlobalTheory_RingBasics__C_one_5c042d22c20c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:18.051283+00:00
-- url     : https://prove2.me/submissions/cd27b883-edaa-4362-9d72-3b028d5fabb6

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_8f.hex_37.Thm_P2M_FrobeniusComplexOne_Bridge_RingBasics__C_one_6ba192f7a3c9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RingBasics
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.RingBasics
theorem _root_.solution (x : ℂ_[p]) : Per.σC (1 : Per.Gq p) x = x := by
  first | exact @FrobeniusComplexOne.Bridge.RingBasics.σC_one | exact FrobeniusComplexOne.Bridge.RingBasics.σC_one .. | (intros; apply FrobeniusComplexOne.Bridge.RingBasics.σC_one <;> assumption)
end GlobalTheory.RingBasics
