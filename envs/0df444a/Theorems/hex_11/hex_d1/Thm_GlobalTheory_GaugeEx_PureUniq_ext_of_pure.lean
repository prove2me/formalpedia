-- Prove2me | Theorems.hex_11.hex_d1.Thm_GlobalTheory_GaugeEx_PureUniq_ext_of_pure
-- name    : GlobalTheory.GaugeEx.PureUniq.ext_of_pure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:13:39.444443+00:00
-- url     : https://prove2.me/theorems/11d12720-1e3a-5b4f-8a1b-76bd2543253f
-- title:
--   Pure Uniq: ext of pure
-- statement:
--   The Pure Uniq construction uses the ext of pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicTupleMeasureExtOfPureTensorIntegrals.lean#L59-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicTupleMeasureExtOfPureTensorIntegrals.lean#L59-L204

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_61.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTupleMeasureExtOfPureTensorIntegrals
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.GaugeEx.PureUniq.ext_of_pure {X I Z₀ : Type} {Z : I → Type} [mX : MeasurableSpace X] [Countable I]
    [TopologicalSpace Z₀] [T2Space Z₀] [LocallyCompactSpace Z₀] [SecondCountableTopology Z₀]
    [MeasurableSpace Z₀] [BorelSpace Z₀]
    [∀ v, TopologicalSpace (Z v)] [∀ v, T2Space (Z v)] [∀ v, LocallyCompactSpace (Z v)]
    [∀ v, TotallyDisconnectedSpace (Z v)] [∀ v, SecondCountableTopology (Z v)]
    [∀ v, MeasurableSpace (Z v)] [∀ v, BorelSpace (Z v)]
    (p : X → Z₀) (q : ∀ v, X → Z v) (L : ∀ v, Set (Z v)) (hL : ∀ v, IsCompact (L v) ∧ IsOpen (L v))
    (he : MeasurableEmbedding fun x => (p x, fun v => q v x))
    (hr : ∀ x, ∀ᶠ v in Filter.cofinite, q v x ∈ L v) (ν ν' : Measure X)
    (h : ∀ K : ∀ v, Set (Z v), (∀ v, IsCompact (K v) ∧ IsOpen (K v)) →
      (∀ᶠ v in Filter.cofinite, K v = L v) → ∀ g : Z₀ → ℝ, Continuous g → HasCompactSupport g →
      IntegrableOn (fun x => g (p x)) {x | ∀ v, q v x ∈ K v} ν ∧
      IntegrableOn (fun x => g (p x)) {x | ∀ v, q v x ∈ K v} ν' ∧
      ∫ x in {x | ∀ v, q v x ∈ K v}, g (p x) ∂ν = ∫ x in {x | ∀ v, q v x ∈ K v}, g (p x) ∂ν') :
    ν = ν' := by sorry
