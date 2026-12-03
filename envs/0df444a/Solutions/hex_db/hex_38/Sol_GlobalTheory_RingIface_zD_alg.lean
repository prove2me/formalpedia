-- Prove2me | solution 1 for GlobalTheory.RingIface.zD_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:33:22.893085+00:00
-- url     : https://prove2.me/submissions/97d5cb57-cd07-41c2-8eaa-2b5b659cfe03

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_49.hex_51.Thm_GlobalTheory_RingIface_zD_eq_alg
import Theorems.hex_51.hex_e7.Thm_DeRhamGeneratorAlgebra_Bridge_zD_eq_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RingIface
open Formalism Reformulated.AutPerF
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.RingIface
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (z : ℤ_[l]), Formalism.Per.zD l z = algebraMap (Formalism.Per.BdRp l) (Formalism.Per.BdR l) (algebraMap (Formalism.Per.AinfP l) (Formalism.Per.BdRp l) (algebraMap (Formalism.Per.Ainf l) (Formalism.Per.AinfP l) (Formalism.Per.zA l z))) := by
  first | exact @DeRhamGeneratorAlgebra.Bridge.zD_eq_alg | exact DeRhamGeneratorAlgebra.Bridge.zD_eq_alg .. | (intros; apply DeRhamGeneratorAlgebra.Bridge.zD_eq_alg <;> assumption)
end GlobalTheory.RingIface
