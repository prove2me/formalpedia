-- Prove2me | Theorems.hex_21.hex_96.Thm_GlobalTheory_SnMass_ReCoords_comap_bij
-- name    : GlobalTheory.SnMass.ReCoords.comap_bij
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:00:26.922553+00:00
-- url     : https://prove2.me/theorems/21969aa7-5828-51b7-a2ef-4758597d380a
-- title:
--   Re Coords: comap bij
-- statement:
--   The Re Coords construction uses the comap bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCmExtensionMixedSpaceRealCoords.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCmExtensionMixedSpaceRealCoords.lean#L8-L19

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_aa.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCmExtensionMixedSpaceRealCoords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.ReCoords

theorem GlobalTheory.SnMass.ReCoords.comap_bij (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsTotallyReal F] [IsTotallyComplex E] (h2 : Module.finrank F E = 2) :
    Function.Bijective fun w : InfinitePlace E => w.comap (algebraMap F E) := by sorry
