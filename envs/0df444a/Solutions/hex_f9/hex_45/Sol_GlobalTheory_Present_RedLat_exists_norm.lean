-- Prove2me | solution 1 for GlobalTheory.Present.RedLat.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:25:40.493132+00:00
-- url     : https://prove2.me/submissions/3f19fda3-5bf7-4603-82ad-341af953eb93

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_84.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLattice
import Theorems.hex_71.hex_ea.Thm_GlobalTheory_Present_RedLat_one_mem_del
import Theorems.hex_95.hex_95.Thm_GlobalTheory_Present_RedLat_prod_del
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Present GlobalTheory.Present.RedLat
open scoped LaurentSeries PowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀) {k : Type} [Field k] [Algebra O k]
namespace GlobalTheory.Present.RedLat
theorem _root_.solution : ∃ u u' : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ u = u) ∧ u = u' * PowerSeries.X ∧
    PowerSeries.map (algebraMap O k) u ≠ 0 := by
  classical
  refine ⟨∏ δ ∈ W.DelF, W.γ₀ δ PowerSeries.X, ∏ δ ∈ W.DelF.erase 1, W.γ₀ δ PowerSeries.X, ?_, ?_, ?_⟩
  · intro d hd
    rw [map_prod, ← prod_del W (fun δ => W.γ₀ δ PowerSeries.X) hd]
    refine Finset.prod_congr rfl fun δ _ => ?_
    rw [map_mul]
    rfl
  · rw [← Finset.prod_erase_mul _ _ (one_mem_del W), map_one]
    rfl
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro δ _ h
    have := congrArg (PowerSeries.coeff 1) h
    rw [PowerSeries.coeff_map, (W.γ₀_X δ).2, map_zero] at this
    exact ((W.χΓ δ).isUnit.map (algebraMap O k)).ne_zero this
end GlobalTheory.Present.RedLat
