-- Prove2me | solution 1 for GlobalTheory.PlaceInt.exists_algHom_evC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:10:17.595826+00:00
-- url     : https://prove2.me/submissions/b5ac872b-a39c-4445-b654-3a07d6019813

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Theorems.hex_7f.hex_79.Thm_GlobalTheory_PlaceInt_mem_maximalIdeal_mvPowerSeries_iff
import Theorems.hex_6c.hex_66.Thm_GlobalTheory_PlaceInt_isAdicComplete_mvPowerSeries_finite
import Theorems.hex_ab.hex_77.Thm_GlobalTheory_mvPowerSeries_eval_of_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt
variable {V : Type} [CommRing V] [IsLocalRing V]
variable [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V]
variable {σ τ : Type} [Finite σ] [Finite τ]
namespace GlobalTheory.PlaceInt
theorem _root_.solution (a : σ → MvPowerSeries τ V)
    (ha : ∀ j, MvPowerSeries.constantCoeff (a j) ∈ maximalIdeal V) :
    ∃ ψ : MvPowerSeries σ V →ₐ[V] MvPowerSeries τ V, ∀ j, ψ (MvPowerSeries.X j) = a j := by
  have := isAdicComplete_mvPowerSeries_finite (V := V) τ
  refine (GlobalTheory.mvPowerSeries_eval_of_pow_mem (MvPowerSeries τ V) (maximalIdeal _) σ a
    (fun j => ⟨1, ?_⟩)).1 inferInstance V
  rw [pow_one, mem_maximalIdeal_mvPowerSeries_iff]
  exact ha j
end GlobalTheory.PlaceInt
