-- Prove2me | Theorems.hex_13.hex_68.Thm_GlobalTheory_SnMass_SkewVol_mixedCoords_mixedEmbedding
-- name    : GlobalTheory.SnMass.SkewVol.mixedCoords_mixedEmbedding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:04:19.73677+00:00
-- url     : https://prove2.me/theorems/13681626-5450-5607-8c79-4e91b5775350
-- title:
--   Skew Vol: mixed Coords mixed Embedding
-- statement:
--   The Skew Vol construction uses the mixed Coords mixed Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMixedSpaceReImCoordsTotallyComplex.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMixedSpaceReImCoordsTotallyComplex.lean#L61-L63

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_ff.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMixedSpaceReImCoordsTotallyComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.SkewVol
open NumberField.InfinitePlace

theorem GlobalTheory.SnMass.SkewVol.mixedCoords_mixedEmbedding (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
    (x : E) : mixedCoords E (mixedEmbedding E x) = (reV x, imV x) := by sorry
