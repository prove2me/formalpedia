-- Prove2me | Theorems.hex_05.hex_57.Thm_GlobalTheory_SnMass_NEntry_unip
-- name    : GlobalTheory.SnMass.NEntry.unip
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:03.36542+00:00
-- url     : https://prove2.me/theorems/05578f3b-8b6e-5b6d-abf8-0f5f2bf9ea7d
-- title:
--   NEntry: unip
-- statement:
--   The NEntry construction uses the unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentCoordinates.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentCoordinates.lean#L17-L35

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Definitions.hex_0d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.SnMass
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.NEntry
variable {k r : ℕ}

theorem GlobalTheory.SnMass.NEntry.unip {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (N : V →ₗ[ℝ] V) (P : ℕ → V → Prop) (m : ℕ)
    (h0 : ∀ v, P 0 v) (h1 : ∀ n v, P n v → P (n + 1) (N v)) (h2 : ∀ v, P m v → v = 0) :
    MeasurePreserving (fun v => v + N v) μ μ ∧ Function.Bijective fun v => v + N v := by sorry
