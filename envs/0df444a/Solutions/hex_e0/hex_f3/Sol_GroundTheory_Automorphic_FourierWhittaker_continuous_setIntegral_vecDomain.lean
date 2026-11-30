-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.continuous_setIntegral_vecDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:38:36.570188+00:00
-- url     : https://prove2.me/submissions/c687d228-45f6-4298-88f0-1081a66fbc46

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_8e.hex_64.Thm_GroundTheory_Automorphic_FourierWhittaker_isCompact_closure_vecDomain
import Theorems.hex_9b.hex_66.Thm_GroundTheory_Automorphic_FourierWhittaker_measurableSet_vecDomain
import Theorems.hex_1b.hex_aa.Thm_GroundTheory_Automorphic_FourierWhittaker_vecMeasure_vecDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [FirstCountableTopology X]
    {H : X → (ι → 𝔸[K]) → ℂ} (hH : Continuous (Function.uncurry H)) :
    Continuous fun x => ∫ y in vecDomain K ι, H x y ∂vecMeasure K ι := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds x₀
  obtain ⟨M, hM⟩ := (hNc.prod (isCompact_closure_vecDomain (K := K) (ι := ι))).exists_bound_of_continuousOn
    hH.continuousOn
  have : IsFiniteMeasure ((vecMeasure K ι).restrict (vecDomain K ι)) := ⟨by
    rw [Measure.restrict_apply_univ, vecMeasure_vecDomain]; exact ENNReal.one_lt_top⟩
  refine continuousAt_of_dominated (bound := fun _ => M)
    (Eventually.of_forall fun x => (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const M)
    (ae_of_all _ fun y => (hH.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [hN] with x hx
  refine (ae_restrict_iff' measurableSet_vecDomain).2 (ae_of_all _ fun y hy => ?_)
  exact hM (x, y) ⟨hx, subset_closure hy⟩
end GroundTheory.Automorphic.FourierWhittaker
