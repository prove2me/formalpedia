-- Prove2me | Theorems.hex_29.hex_fa.Thm_GlobalTheory_SUVol_eq_zero_of_trForm
-- name    : GlobalTheory.SUVol.eq_zero_of_trForm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:43:36.275959+00:00
-- url     : https://prove2.me/theorems/29fac4b6-c359-5d45-8f30-a351a012b982
-- title:
--   SUVol: eq zero of tr Form
-- statement:
--   The SUVol construction uses the eq zero of tr Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L214-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L214-L240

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

theorem GlobalTheory.SUVol.eq_zero_of_trForm [Fintype ι] (hH : ∀ i, (H i).IsHermitian ∧ (H i).det ≠ 0) (X : suLie H)
    (h : ∀ Y : suLie H, trForm X.1 Y.1 = 0) : X = 0 := by sorry
