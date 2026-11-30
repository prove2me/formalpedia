-- Prove2me | Theorems.hex_1f.hex_71.Thm_GlobalTheory_GaugeEx_ProdTransport_abstract_transport
-- name    : GlobalTheory.GaugeEx.ProdTransport.abstract_transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:13:42.268136+00:00
-- url     : https://prove2.me/theorems/1f716606-16e8-5191-b771-c6e6ee1b2c6f
-- title:
--   Prod Transport: abstract transport
-- statement:
--   The Prod Transport construction uses the abstract transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L33-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L33-L124

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActio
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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ProdTransport

theorem GlobalTheory.GaugeEx.ProdTransport.abstract_transport {ι X Xi : Type*} {Xv : ι → Type*} [MeasurableSpace X] [MeasurableSpace Xi]
    [∀ v, MeasurableSpace (Xv v)] (pI : X → Xi) (pv : ∀ v, X → Xv v) (hpv : ∀ v, Measurable (pv v))
    (L : ∀ v, Set (Xv v)) (hL : ∀ v, MeasurableSet (L v))
    (T : X ≃ᵐ X) (Ti : Xi → Xi) (Tv : ∀ v, Xv v → Xv v) (hTi : Measurable Ti)
    (hTv : ∀ v, Measurable (Tv v)) (hci : ∀ x, pI (T x) = Ti (pI x))
    (hcv : ∀ v x, pv v (T x) = Tv v (pv v x)) (S₀ : Finset ι) (hS₀ : ∀ v ∉ S₀, Tv v ⁻¹' L v = L v)
    (ν : Measure X) (mi : Measure Xi) (mv : ∀ v, Measure (Xv v))
    (hfin : ∀ v, mv v (Tv v ⁻¹' L v) ≠ ∞)
    (hsum : Summable fun v => |((mv v).map (Tv v) (L v)).toReal - 1|)
    (H : ∀ (S : Finset ι) (fi : Xi → ℝ≥0∞) (fv : ∀ v, Xv v → ℝ≥0∞),
      Measurable fi → (∀ v, Measurable (fv v)) →
      ∫⁻ x in {x | ∀ v ∉ S, pv v x ∈ L v}, fi (pI x) * ∏ v ∈ S, fv v (pv v x) ∂ν =
        (∫⁻ y, fi y ∂mi) * (∏ v ∈ S, ∫⁻ y, fv v y ∂(mv v)) *
          ENNReal.ofReal (∏' v : {v // v ∉ S}, (mv v.1 (L v.1)).toReal))
    (S : Finset ι) (fi : Xi → ℝ≥0∞) (fv : ∀ v, Xv v → ℝ≥0∞)
    (hfi : Measurable fi) (hfv : ∀ v, Measurable (fv v)) :
    ∫⁻ x in {x | ∀ v ∉ S, pv v x ∈ L v}, fi (pI x) * ∏ v ∈ S, fv v (pv v x) ∂(ν.map T) =
      (∫⁻ y, fi y ∂(mi.map Ti)) * (∏ v ∈ S, ∫⁻ y, fv v y ∂((mv v).map (Tv v))) *
        ENNReal.ofReal (∏' v : {v // v ∉ S}, ((mv v.1).map (Tv v.1) (L v.1)).toReal) := by sorry
