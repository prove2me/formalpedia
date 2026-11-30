-- Prove2me | Theorems.hex_35.hex_f3.Thm_GlobalTheory_GaugeEx_PureUniq_finiteOnCompacts_of_integrable
-- name    : GlobalTheory.GaugeEx.PureUniq.finiteOnCompacts_of_integrable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:13:38.66629+00:00
-- url     : https://prove2.me/theorems/35f3cc04-b8a7-535e-a01d-cecd0f666932
-- title:
--   Pure Uniq: finite On Compacts of integrable
-- statement:
--   The Pure Uniq construction uses the finite On Compacts of integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicTupleMeasureExtOfPureTensorIntegrals.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicTupleMeasureExtOfPureTensorIntegrals.lean#L12-L21

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_61.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTupleMeasureExtOfPureTensorIntegrals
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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.PureUniq

theorem GlobalTheory.GaugeEx.PureUniq.finiteOnCompacts_of_integrable {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [LocallyCompactSpace Z] [MeasurableSpace Z] (m : Measure Z)
    (h : ∀ g : Z → ℝ, Continuous g → HasCompactSupport g → Integrable g m) :
    IsFiniteMeasureOnCompacts m := by sorry
