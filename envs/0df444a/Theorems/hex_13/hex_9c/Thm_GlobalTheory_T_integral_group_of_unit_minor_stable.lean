-- Prove2me | Theorems.hex_13.hex_9c.Thm_GlobalTheory_T_integral_group_of_unit_minor_stable
-- name    : GlobalTheory.T.integral_group_of_unit_minor_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:51:29.173551+00:00
-- url     : https://prove2.me/theorems/139cf3d1-718a-5df5-a8ab-9d38179c21a9
-- title:
--   T: integral group of unit minor stable
-- statement:
--   The T construction uses the integral group of unit minor stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGroupOfUnitMinorStableStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGroupOfUnitMinorStableStatement.lean#L11-L14

import Mathlib
import Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGroupOfUnitMinorStable
import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_d1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGroupOfUnitMinorStableStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_group_of_unit_minor_stable : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ)
    (E : GL (Fin n) k) (Y : Matrix (Fin n) (Fin d) k), Y ∈ GlobalTheory.FullRankCoinv.UnitMinor.unitMinorSet k n d →
    E.val * Y ∈ GlobalTheory.FullRankCoinv.UnitMinor.unitMinorSet k n d → E ∈ GlobalTheory.SplitWeil.KO k (Fin n) := by sorry
