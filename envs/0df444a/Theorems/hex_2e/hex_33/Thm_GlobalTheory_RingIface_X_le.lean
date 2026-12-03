-- Prove2me | Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
-- name    : GlobalTheory.RingIface.X.le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:27.726832+00:00
-- url     : https://prove2.me/theorems/2e330f44-13b8-5f7c-8af1-3a13fbb413b8
-- title:
--   X: le
-- statement:
--   The X construction uses the le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingIface.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingIface.lean#L23-L26

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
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
open GlobalTheory.RingIface.X
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.RingIface.X.le (S : Subalgebra (Per.Ainf l) (Per.AinfP l)) (h : ∀ x : Per.Ainf l, Per.θ l x = 0 → ∀ (n : ℕ) (y : Per.AinfP l),
    y ∈ Per.Acris0 l → ((n.factorial : ℕ) : Per.AinfP l) * y = algebraMap (Per.Ainf l) (Per.AinfP l) x ^ n → y ∈ S) :
    Per.Acris0 l ≤ S := by sorry
