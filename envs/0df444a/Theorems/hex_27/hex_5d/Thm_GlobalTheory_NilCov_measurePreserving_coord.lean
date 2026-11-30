-- Prove2me | Theorems.hex_27.hex_5d.Thm_GlobalTheory_NilCov_measurePreserving_coord
-- name    : GlobalTheory.NilCov.measurePreserving_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:36:50.51629+00:00
-- url     : https://prove2.me/theorems/275d1c07-8657-5b77-8422-aea8b7f69eb1
-- title:
--   Nil Cov: measure Preserving coord
-- statement:
--   The Nil Cov construction uses the measure Preserving coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeLeProdLayersUnipotent.lean#L35-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeLeProdLayersUnipotent.lean#L35-L106

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_b0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingTriangularShearStatement
import Definitions.hex_c5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoVolumeSublevelDivPowStatement
import Definitions.hex_bb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeProductOverGradingLayersStatement
import Definitions.hex_bb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLieCoordinatesStatement
import Definitions.hex_b4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceCoordSqSumLeHilbertSchmidtUnitaryGroupStatement
import Definitions.hex_27.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeLeProdLayersUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCov
variable {n : ℕ} {ε : Fin n → Bool} {d : ℕ}

theorem GlobalTheory.NilCov.measurePreserving_coord {m : ℕ} {A : ℕ → Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    {E : Fin d → Matrix (Fin n) (Fin n) ℂ} {deg : Fin d → ℕ}
    (hle : ∀ c, A (c + 1) ≤ A c) (hm : A m = ⊥)
    (hmul : ∀ c, ∀ X ∈ A c, ∀ Y ∈ A 0, X * Y ∈ A (c + 1) ∧ Y * X ∈ A (c + 1))
    (hinv : ∀ c, ∀ X ∈ A c, Jm ε * Xᴴ * Jm ε ∈ A c)
    (hE : ∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0)
    (hsp : ∀ c X, (X ∈ A c ∧ inG ε X) ↔ X ∈ Submodule.span ℝ (E '' {i | c ≤ deg i}))
    {ν : Measure (UJ ε)} (hν : IsGaugeSub {g | uMat g - 1 ∈ A 0} d ν) :
    MeasurePreserving (fun (g : UJ ε) (i : Fin d) => ipL (E i) (uMat g - 1)) ν volume := by sorry
