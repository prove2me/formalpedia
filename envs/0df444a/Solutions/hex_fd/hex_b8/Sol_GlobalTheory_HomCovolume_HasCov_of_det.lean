-- Prove2me | solution 1 for GlobalTheory.HomCovolume.HasCov.of_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:36:57.68543+00:00
-- url     : https://prove2.me/submissions/6257e846-5c9e-4f40-9949-3edc768a031d

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
namespace GlobalTheory.HomCovolume
namespace HasCov
theorem _root_.solution {μ : Measure V} [μ.IsAddHaarMeasure] (f : V →ₗ[ℝ] V)
    (hf : LinearMap.det f ≠ 0) {L L' : Submodule ℤ V} (h : ∀ x, x ∈ L ↔ f x ∈ L') {c : ℝ}
    (hc : HasCov μ L' c) : HasCov μ L (c / |LinearMap.det f|) := by
  obtain ⟨hd, hz, hcov⟩ := hc
  let e : V ≃L[ℝ] V := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hf)).toContinuousLinearEquiv
  have he : ∀ x, e x = f x := fun x => LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hf) x
  have hL : L = ZLattice.comap ℝ L' (e : V →ₗ[ℝ] V) := by
    ext x
    rw [h x, ← he x]
    rfl
  subst hL
  refine ⟨ZLattice.comap_discreteTopology ℝ L' e.continuous e.injective, inferInstance, ?_⟩
  have hmp : MeasurePreserving e μ (Measure.map e μ) :=
    ⟨e.continuous.measurable, rfl⟩
  rw [ZLattice.covolume_comap L' (Measure.map e μ) μ hmp]
  have hmap : Measure.map e μ = ENNReal.ofReal |(LinearMap.det f)⁻¹| • μ := by
    have hfun : (e : V → V) = f := funext he
    rw [hfun]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar μ hf
  let b := Module.Free.chooseBasis ℤ L'
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L' _ (ZLattice.isAddFundamentalDomain b _),
    hmap, measureReal_ennreal_smul_apply, ← hcov,
    ZLattice.covolume_eq_measure_fundamentalDomain L' μ (ZLattice.isAddFundamentalDomain b μ),
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, div_eq_inv_mul]
end HasCov
end GlobalTheory.HomCovolume
