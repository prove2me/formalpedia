-- Prove2me | Theorems.hex_2e.hex_cb.Thm_GlobalTheory_FullRankCoinv_LeftScale_matInt_sum
-- name    : GlobalTheory.FullRankCoinv.LeftScale.matInt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:07:24.743137+00:00
-- url     : https://prove2.me/theorems/2ecb4235-1e68-58c4-9e19-bb3336e14061
-- title:
--   Left Scale: mat Int sum
-- statement:
--   The Left Scale construction uses the mat Int sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOfMemSB.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOfMemSB.lean#L63-L69

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMemSB
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.LeftScale
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.LeftScale.matInt_sum [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure] {n d : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin d) k → ℂ)
    (hf : ∀ i ∈ s, f i ∈ GlobalTheory.WeilM.SB (Matrix (Fin n) (Fin d) k)) :
    matInt ν (∑ i ∈ s, f i) = ∑ i ∈ s, matInt ν (f i) := by sorry
