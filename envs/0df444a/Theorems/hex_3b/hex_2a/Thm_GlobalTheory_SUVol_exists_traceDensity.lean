-- Prove2me | Theorems.hex_3b.hex_2a.Thm_GlobalTheory_SUVol_exists_traceDensity
-- name    : GlobalTheory.SUVol.exists_traceDensity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:01:40.829229+00:00
-- url     : https://prove2.me/theorems/3b2acd26-896f-524a-b9b5-a353e73f9732
-- title:
--   SUVol: exists trace Density
-- statement:
--   The SUVol construction uses the exists trace Density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L262-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L262-L307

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.SUVol.exists_traceDensity : ∀ (ι : Type) [Fintype ι] (r : ℕ) (H : ι → Matrix (Fin r) (Fin r) ℂ),
    (∀ i, (H i).IsHermitian ∧ (H i).det ≠ 0) → ∀ [MeasurableSpace (suGrp H)] [BorelSpace (suGrp H)]
    (m : Measure (suGrp H)), m.IsHaarMeasure → ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ TraceDensity H m c := by sorry
