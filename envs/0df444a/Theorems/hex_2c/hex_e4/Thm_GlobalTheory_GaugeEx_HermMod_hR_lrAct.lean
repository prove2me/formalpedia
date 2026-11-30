-- Prove2me | Theorems.hex_2c.hex_e4.Thm_GlobalTheory_GaugeEx_HermMod_hR_lrAct
-- name    : GlobalTheory.GaugeEx.HermMod.hR_lrAct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:59:00.832428+00:00
-- url     : https://prove2.me/theorems/2ce4feea-6e8a-5a85-95a6-13afe1af89da
-- title:
--   Herm Mod: h R lr Act
-- statement:
--   The Herm Mod construction uses the h R lr Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarMeasureGramGL2ActionTensor.lean#L178-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarMeasureGramGL2ActionTensor.lean#L178-L185

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_28.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusTensorEqModulusNorm
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensor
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

theorem GlobalTheory.GaugeEx.HermMod.hR_lrAct {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (γ : Matrix (Fin 2) (Fin 2) (R ⊗[F] E))
    (X : Fin 2 → Fin M → R ⊗[F] E) (a b : Fin 2) :
    hR R σ J (lrAct 1 γ X a) (lrAct 1 γ X b) =
      sigR R σ (γ 0 a) * γ 0 b * hR R σ J (X 0) (X 0) + sigR R σ (γ 0 a) * γ 1 b * hR R σ J (X 0) (X 1) +
      sigR R σ (γ 1 a) * γ 0 b * hR R σ J (X 1) (X 0) + sigR R σ (γ 1 a) * γ 1 b * hR R σ J (X 1) (X 1) := by sorry
