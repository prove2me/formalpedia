-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_open_000f2308d4aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:43.781815+00:00
-- url     : https://prove2.me/submissions/0b33e856-70b0-4db8-a06c-0547ec333953

import Mathlib
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Theorems.hex_8d.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_fibSum_nonneg_0b57bf0287d9
import Theorems.hex_57.hex_21.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_piece_a814724ba486
import Theorems.hex_cb.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_inj_cover
import Theorems.hex_39.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_tsum_finsum_disjointed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MeasureTheory Set Filter Function ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
variable {e : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
theorem _root_.solution {O : Set (Fin e → ℂ)} (hO : IsOpen O) {Q : (Fin e → ℂ) → (Fin e → ℂ)}
    (hQ : ∀ u ∈ O, AnalyticAt ℂ Q u ∧
      LinearMap.det (fderiv ℂ Q u : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0)
    {h : (Fin e → ℂ) → ℝ} (hh : ∀ u, 0 ≤ h u) (hm : Measurable fun u : O => h u)
    (hfin : ∀ᵐ y, (O ∩ Q ⁻¹' {y}).Finite) :
    AEMeasurable (fun y => ENNReal.ofReal (fibSum O Q h y)) ∧
      ∫⁻ y, ENNReal.ofReal (fibSum O Q h y) = ∫⁻ u in O, ENNReal.ofReal (h u) := by
  obtain ⟨W, hWo, hWO, hWinj, hWU⟩ := exists_inj_cover hQ hO
  set D := disjointed W with hDdef
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed fun n => (hWo n).measurableSet
  have hDsub : ∀ n, D n ⊆ W n := disjointed_subset W
  have hDU : ⋃ n, D n = O := iUnion_disjointed.trans hWU
  have hDd : Pairwise (Disjoint on D) := disjoint_disjointed W
  have hDO : ∀ n, D n ⊆ O := fun n => (hDsub n).trans (hWO n)
  have hp : ∀ n, Measurable (fun y => ENNReal.ofReal (fibSum (D n) Q h y)) ∧
      ∫⁻ y, ENNReal.ofReal (fibSum (D n) Q h y) = ∫⁻ u in D n, ENNReal.ofReal (h u) := fun n =>
    lintegral_fibSum_piece (hDm n) (fun u hu => (hQ u (hDO n hu)).1.differentiableAt)
      (fun u hu => (hQ u (hDO n hu)).2) ((hWinj n).mono (hDsub n))
      (hm.comp (f := fun u : D n => (⟨u.1, hDO n u.2⟩ : O)) measurable_subtype_coe.subtype_mk)
  have hae : (fun y => ENNReal.ofReal (fibSum O Q h y)) =ᵐ[volume]
      fun y => ∑' n, ENNReal.ofReal (fibSum (D n) Q h y) := by
    filter_upwards [hfin] with y hy
    have hT : {n | (D n ∩ Q ⁻¹' {y}).Nonempty}.Finite := by
      refine (hy.biUnion fun u _ => (show {n | u ∈ D n}.Subsingleton from
        fun n hn m hm => by_contra fun hnm => Set.disjoint_left.mp (hDd hnm) hn hm).finite).subset ?_
      rintro n ⟨u, hu, hq⟩
      exact mem_iUnion₂.mpr ⟨u, ⟨hDO n hu, hq⟩, hu⟩
    have hsum : Summable fun n => fibSum (D n) Q h y :=
      summable_of_ne_finset_zero (s := hT.toFinset) fun n hn => by
        have : D n ∩ Q ⁻¹' {y} = ∅ := by
          rw [Set.Finite.mem_toFinset] at hn
          exact not_nonempty_iff_eq_empty.mp hn
        simp [fibSum, this]
    show ENNReal.ofReal (∑ᶠ u ∈ O ∩ Q ⁻¹' {y}, h u / jacN Q u) = _
    rw [← tsum_finsum_disjointed hDd hDU hy (fun u => h u / jacN Q u)]
    exact ENNReal.ofReal_tsum_of_nonneg (f := fun n => fibSum (D n) Q h y)
      (fun n => fibSum_nonneg _ _ hh y) hsum
  refine ⟨(Measurable.tsum fun n => (hp n).1).aemeasurable.congr hae.symm, ?_⟩
  rw [lintegral_congr_ae hae, lintegral_tsum fun n => (hp n).1.aemeasurable,
    tsum_congr fun n => (hp n).2, ← lintegral_iUnion hDm hDd, hDU]
end GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
