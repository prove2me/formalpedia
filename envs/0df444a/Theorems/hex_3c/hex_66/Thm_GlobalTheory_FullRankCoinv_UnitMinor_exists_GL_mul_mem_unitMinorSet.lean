-- Prove2me | Theorems.hex_3c.hex_66.Thm_GlobalTheory_FullRankCoinv_UnitMinor_exists_GL_mul_mem_unitMinorSet
-- name    : GlobalTheory.FullRankCoinv.UnitMinor.exists_GL_mul_mem_unitMinorSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:13:25.87533+00:00
-- url     : https://prove2.me/theorems/3c662df3-773e-5fa2-823a-ef49101add51
-- title:
--   Unit Minor: exists GL mul mem unit Minor Set
-- statement:
--   The Unit Minor construction uses the exists GL mul mem unit Minor Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitMinorTranslate.lean#L41-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitMinorTranslate.lean#L41-L85

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_64.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorTranslate
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.UnitMinor

theorem GlobalTheory.FullRankCoinv.UnitMinor.exists_GL_mul_mem_unitMinorSet (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n d : ℕ) (Y : Matrix (Fin n) (Fin d) k) (hY : Y.rank = n) :
    ∃ E : GL (Fin n) k, E.val * Y ∈ unitMinorSet k n d := by sorry
