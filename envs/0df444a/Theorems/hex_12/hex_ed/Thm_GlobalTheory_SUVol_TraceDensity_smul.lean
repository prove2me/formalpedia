-- Prove2me | Theorems.hex_12.hex_ed.Thm_GlobalTheory_SUVol_TraceDensity_smul
-- name    : GlobalTheory.SUVol.TraceDensity.smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:22:20.33637+00:00
-- url     : https://prove2.me/theorems/12ed0e99-2c4e-5919-9f51-81d35b628ce8
-- title:
--   Trace Density: smul
-- statement:
--   The Trace Density construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L309-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L309-L315

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol
open MeasureTheory Filter Topology Matrix Metric Set
open scoped ENNReal NNReal
variable {ι : Type} {r : ℕ} {H : ι → Matrix (Fin r) (Fin r) ℂ}

theorem GlobalTheory.SUVol.TraceDensity.smul [Fintype ι] [MeasurableSpace (suGrp H)] {m : Measure (suGrp H)} {c : ℝ≥0∞}
    (h : TraceDensity H m c) (a : ℝ≥0) : TraceDensity H (a • m) (a * c) := by sorry
