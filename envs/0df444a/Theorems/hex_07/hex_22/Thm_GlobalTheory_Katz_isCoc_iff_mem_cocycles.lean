-- Prove2me | Theorems.hex_07.hex_22.Thm_GlobalTheory_Katz_isCoc_iff_mem_cocycles
-- name    : GlobalTheory.Katz.isCoc_iff_mem_cocycles
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:40:54.181859+00:00
-- url     : https://prove2.me/theorems/0722723f-d79c-5844-9cd7-7534570d8e89
-- title:
--   Katz: is Coc iff mem cocycles
-- statement:
--   The Katz construction uses the is Coc iff mem cocycles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricFormalGroupCocycleIffMemCocycles.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricFormalGroupCocycleIffMemCocycles.lean#L17-L44

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_08.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupChartCoboundaryTwoCoordStatement
import Definitions.hex_5d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedChartEvalSquareVariablesSwapConstantStatement
import Definitions.hex_5a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEvalCubeLevelsStatement
import Definitions.hex_35.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionsEqSeriesInChartStatement
import Definitions.hex_6f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSquareCoordinatesPresentLevelsStatement
import Definitions.hex_96.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFormalGroupCocycleIffMemCocycles
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz

theorem GlobalTheory.Katz.isCoc_iff_mem_cocycles : ∀ (p : ℕ) (k : Type) [CommRing k] (d : ℕ) (G : PDivGroup p k)
    (c : Chart G d), ∀ (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k), c.IsLawOf μ →
    ∀ s, IsCoc μ s ↔ (fun n => c.ev₂ n s) ∈ G.cocycles := by sorry
