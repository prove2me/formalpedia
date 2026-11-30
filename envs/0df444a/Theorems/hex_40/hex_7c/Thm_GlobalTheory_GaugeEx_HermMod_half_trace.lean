-- Prove2me | Theorems.hex_40.hex_7c.Thm_GlobalTheory_GaugeEx_HermMod_half_trace
-- name    : GlobalTheory.GaugeEx.HermMod.half_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:55:26.918259+00:00
-- url     : https://prove2.me/theorems/407cc308-d93f-5f18-912d-fdcea67d6164
-- title:
--   Herm Mod: half trace
-- statement:
--   The Herm Mod construction uses the half trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarMeasureGramGL2ActionTensor.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarMeasureGramGL2ActionTensor.lean#L147-L152

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_28.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusTensorEqModulusNorm
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.HermMod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E}
variable (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.GaugeEx.HermMod.half_trace (h : IsCMExt F E σ) {z : R ⊗[F] E} (hs : sigR R σ z = z) :
    algebraMap R (R ⊗[F] E) (algebraMap F R (1 / 2) * Algebra.trace R (R ⊗[F] E) z) = z := by sorry
