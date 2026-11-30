-- Prove2me | Theorems.hex_22.hex_8d.Thm_GlobalTheory_FrameStep_continuous_into
-- name    : GlobalTheory.FrameStep.continuous_into
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:03.123588+00:00
-- url     : https://prove2.me/theorems/228dd740-8cdc-5859-8956-414748969fc8
-- title:
--   Frame Step: continuous into
-- statement:
--   The Frame Step construction uses the continuous into property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerAnisotropicVectorEquivComplemen.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerAnisotropicVectorEquivComplemen.lean#L196-L203

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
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
noncomputable section
open GlobalTheory GlobalTheory.FrameStep
open Formalism.UG (cT cT_mul cT_one UJ)

theorem GlobalTheory.FrameStep.continuous_into {F E : Type} [Field F] [Field E] [Algebra F E]
    (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) E) {T : Type} [TopologicalSpace T] (f : T → HA R σ J)
    (h1 : Continuous fun t => ((HA.mat R σ J (f t) : GL (Fin M) (R ⊗[F] E)) :
      Matrix (Fin M) (Fin M) (R ⊗[F] E)))
    (h2 : Continuous fun t => ((HA.mat R σ J (f t)⁻¹ : GL (Fin M) (R ⊗[F] E)) :
      Matrix (Fin M) (Fin M) (R ⊗[F] E))) : Continuous f := by sorry
