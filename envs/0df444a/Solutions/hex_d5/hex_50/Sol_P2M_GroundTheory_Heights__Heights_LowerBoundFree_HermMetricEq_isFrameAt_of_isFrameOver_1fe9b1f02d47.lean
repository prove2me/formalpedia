-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_of_isFrameOver_1fe9b1f02d47
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:15:44.9975+00:00
-- url     : https://prove2.me/submissions/e2147301-2e58-4868-b313-ceee570fedb2

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Theorems.hex_e5.hex_de.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_inv_479b6652d33d
import Theorems.hex_f5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_pow_495ef5a0cdf7
import Theorems.hex_5d.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_segreCoord_ne_zero_9705f2e401da
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_f2.hex_32.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_mul_6188985f426a
import Theorems.hex_e9.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_sum_43477de92bb5
import Theorems.hex_ef.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_mul_acfc3014ac29
import Theorems.hex_8f.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_sum_987977a81acd
import Theorems.hex_7b.hex_89.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_regularAt_of_mem_chartRing_ef9b86b3d064
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
variable {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
theorem _root_.solution {W : ChartBundle ℤ (segreCoord y) N E} {c : (k : K) → ι k} {f : Ω}
    {b : Fin N → E} (hb : IsFrameOver y W c f b) (hz : z ∈ mcPts (mCoordIdeal y))
    (hd : InFrameDomain y c f z) : IndefiniteRowSideFullHecke.LowerBoundFree.IsFrameAt y W z b := by
  obtain ⟨hx, -, hf0, -, hiff⟩ := hb
  have hfi : IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y f⁻¹ z := regularAt_inv hf0 hd.2
  have hloc : ∀ a : Ω, (∃ n : ℕ, f ^ n * a ∈ chartRing ℤ (segreCoord y) c) →
      IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y a z := by
    rintro a ⟨n, hn⟩
    have h1 := (regularAt_pow hfi n).mul (IndefiniteRowSideFullHecke.LowerBoundFree.regularAt_of_mem_chartRing hz hd.1 hn)
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hf0, one_pow, one_mul] at h1
  have hsec : ∀ c' : (k : K) → ι k, (∀ k, z ⟨k, c' k⟩ ≠ 0) → ∀ s ∈ W.lat c',
      ∃ a : Fin N → Ω, (∀ q, IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y (a q) z) ∧ s = ∑ q, a q • b q := by
    intro c' hc' s hs
    have hx' := segreCoord_ne_zero hz hc'
    obtain ⟨m, hm⟩ := W.overlap c' c hx' hx s hs
    obtain ⟨a, ha, hae⟩ := (hiff _).1 ⟨0, by rwa [pow_zero, one_smul]⟩
    have hr : IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y ((segreCoord y c / segreCoord y c') ^ m) z :=
      regularAt_pow (IndefiniteRowSideFullHecke.LowerBoundFree.regularAt_of_mem_chartRing hz hc'
        (Algebra.subset_adjoin ⟨c, rfl⟩)) m
    refine ⟨fun q => (segreCoord y c / segreCoord y c') ^ m * a q,
      fun q => hr.mul (hloc _ (ha q)), ?_⟩
    have hone : (segreCoord y c / segreCoord y c') ^ m * (segreCoord y c' / segreCoord y c) ^ m = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm (segreCoord y c) (segreCoord y c'),
        div_self (mul_ne_zero hx' hx), one_pow]
    calc s = ((segreCoord y c / segreCoord y c') ^ m * (segreCoord y c' / segreCoord y c) ^ m) • s := by
          rw [hone, one_smul]
      _ = (segreCoord y c / segreCoord y c') ^ m • ∑ q, a q • b q := by rw [mul_smul, hae]
      _ = ∑ q, ((segreCoord y c / segreCoord y c') ^ m * a q) • b q := by
          rw [Finset.smul_sum]
          simp only [mul_smul]
  refine ⟨fun q => ?_, fun e he => ?_⟩
  · have hex : ∃ n : ℕ, f ^ n • b q ∈ W.lat c := by
      refine (hiff (b q)).2 ⟨Pi.single q 1, fun q' => ⟨0, ?_⟩, ?_⟩
      · rw [pow_zero, one_mul]
        rcases eq_or_ne q' q with rfl | h
        · rw [Pi.single_eq_same]
          exact one_mem _
        · rw [Pi.single_eq_of_ne h]
          exact zero_mem _
      · simp [Pi.single_apply, ite_smul]
    obtain ⟨n, hn⟩ := hex
    refine ⟨c, hd.1, 1, fun _ => (f ^ n)⁻¹, fun _ => f ^ n • b q, fun _ => hn, fun _ => ?_, ?_⟩
    · rw [← inv_pow]
      exact regularAt_pow hfi n
    · rw [Fin.sum_univ_one]
      exact (inv_smul_smul₀ (pow_ne_zero _ hf0) _).symm
  · obtain ⟨c', hc', m, a, s, hs, ha, rfl⟩ := he
    choose α hα hαe using fun l => hsec c' hc' (s l) (hs l)
    refine ⟨fun q => ∑ l, a l * α l q,
      fun q => IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt.sum _ fun l _ => (ha l).mul (hα l q), ?_⟩
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hαe l, Finset.smul_sum]
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
