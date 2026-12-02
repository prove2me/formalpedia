-- Prove2me | Theorems.hex_10.hex_0d.Thm_GlobalTheory_SnMass_VolN_pi_nset_full
-- name    : GlobalTheory.SnMass.VolN.pi_nset_full
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:31:10.298701+00:00
-- url     : https://prove2.me/theorems/100d95f3-9496-5081-814d-26d88ff4ff05
-- title:
--   Vol N: pi nset full
-- statement:
--   The Vol N construction uses the pi nset full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PiUnipotentModelMeasurableFullMeasure.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PiUnipotentModelMeasurableFullMeasure.lean#L21-L35

import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinatesStatement
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PiUnipotentModelMeasurableFullMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN

theorem GlobalTheory.SnMass.VolN.pi_nset_full : ∀ (ι : Type) [Fintype ι] (k r : ℕ), MeasurableSet {x : ι → Mt k r | ∀ w, Matrix.of (x w) ∈ Nset k r} ∧ (Measure.pi fun _ : ι => haarLie (Nset k r) 1) {x : ι → Mt k r | ∀ w, Matrix.of (x w) ∈ Nset k r}ᶜ = 0 := by sorry
