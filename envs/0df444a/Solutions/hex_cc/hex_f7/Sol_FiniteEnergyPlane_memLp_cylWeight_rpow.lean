-- Prove2me | solution 1 for FiniteEnergyPlane.memLp_cylWeight_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T09:33:37.200192+00:00
-- url     : https://prove2.me/submissions/be02b4ba-f0a5-48ec-8791-ff6053b47b78

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_8f.hex_0e.Thm_MeasureTheory_integral_norm_rpow_ball



/-!
# EB child W: `cylWeight Γ₀ ^ β ∈ L⁴(cylDiskMeasure Γ₀)` for `β > 0`
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace EBW

/-- `‖z‖ ^ γ` is integrable on balls around `0` in `ℂ` for `γ > -2`. -/
lemma integrableOn_norm_rpow_ball (γ : ℝ) (hγ : -2 < γ) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ γ) (ball 0 R) := by
  have h := (MeasureTheory.integral_norm_rpow_ball 2 (by norm_num) (γ + 2) (by linarith) R hR).1
  have hγ' : γ + 2 - ((2 : ℕ) : ℝ) = γ := by push_cast; ring
  rw [hγ'] at h
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hmp : MeasurePreserving L := L.measurePreserving
  have hpre : L ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) R = ball (0 : ℂ) R := by
    ext z; simp [L.norm_map]
  have key := (hmp.integrableOn_comp_preimage L.toHomeomorph.measurableEmbedding).2 h
  rw [hpre] at key
  refine key.congr_fun (fun z _ => ?_) measurableSet_ball
  simp [L.norm_map]

/-- `‖z - w‖ ^ γ` is integrable on balls around `w` in `ℂ` for `γ > -2`. -/
lemma integrableOn_norm_sub_rpow_ball (w : ℂ) (γ : ℝ) (hγ : -2 < γ) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => ‖z - w‖ ^ γ) (ball w R) := by
  have h := integrableOn_norm_rpow_ball γ hγ R hR
  have hmp : MeasurePreserving (fun z : ℂ => z - w) volume volume := measurePreserving_sub_right _ w
  have hpre : (fun z : ℂ => z - w) ⁻¹' ball 0 R = ball w R := by
    ext z; simp [dist_eq_norm]
  have key := (hmp.integrableOn_comp_preimage
    (Homeomorph.subRight w).measurableEmbedding).2 h
  rw [hpre] at key
  exact key

lemma cylWeight_nonneg (Γ₀ : Finset ℂ) (z : ℂ) : 0 ≤ cylWeight Γ₀ z :=
  Finset.prod_nonneg fun w _ => norm_nonneg _

lemma cylWeight_continuous (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight
  exact continuous_finsetProd _ fun w _ => (continuous_id.sub continuous_const).norm

lemma cylWeight_pos (Γ₀ : Finset ℂ) {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z := by
  unfold cylWeight
  refine Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 ?_)
  rintro rfl
  exact hz hw

/-- The integrand `w ^ (4β) · w⁻²`. -/
def integrand (Γ₀ : Finset ℂ) (β : ℝ) (z : ℂ) : ℝ :=
  (cylWeight Γ₀ z ^ β) ^ (4 : ℝ) * ((cylWeight Γ₀ z)⁻¹ ^ 2)

lemma integrand_measurable (Γ₀ : Finset ℂ) (β : ℝ) : Measurable (integrand Γ₀ β) := by
  have hc := (cylWeight_continuous Γ₀).measurable
  unfold integrand
  exact ((hc.pow_const β).pow_const (4 : ℝ)).mul (hc.inv.pow_const 2)

lemma integrand_continuousAt (Γ₀ : Finset ℂ) (β : ℝ) (hβ : 0 < β) {z : ℂ}
    (hz : z ∉ (Γ₀ : Set ℂ)) : ContinuousAt (integrand Γ₀ β) z := by
  have hc := (cylWeight_continuous Γ₀).continuousAt (x := z)
  have hpos := cylWeight_pos Γ₀ hz
  unfold integrand
  refine ((hc.rpow_const (Or.inr hβ.le)).rpow_const (Or.inr (by norm_num))).mul ?_
  exact (hc.inv₀ hpos.ne').pow 2

/-- Local integrability at a point of `Γ₀`. -/
lemma integrableAtFilter_puncture (Γ₀ : Finset ℂ) (β : ℝ) (hβ : 0 < β) {w : ℂ} (hw : w ∈ Γ₀) :
    IntegrableAtFilter (integrand Γ₀ β) (𝓝 w) := by
  have hev : ∀ᶠ z in 𝓝 w, ∀ w' ∈ Γ₀.erase w, ‖w - w'‖ / 2 < ‖z - w'‖ := by
    rw [Filter.eventually_all_finset]
    intro w' hw'
    have hne : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hw').symm)
    have ht : Tendsto (fun z : ℂ => ‖z - w'‖) (𝓝 w) (𝓝 ‖w - w'‖) :=
      ((continuous_id.sub continuous_const).norm.tendsto w)
    exact ht.eventually_const_lt (by linarith)
  obtain ⟨η₀, hη₀, hηb⟩ := Metric.eventually_nhds_iff.1 hev
  set η := min η₀ 1 with hη
  have hηp : 0 < η := lt_min hη₀ one_pos
  set m := ∏ w' ∈ Γ₀.erase w, ‖w - w'‖ / 2 with hm
  set M := ∏ w' ∈ Γ₀.erase w, (‖w - w'‖ + 1) with hM
  have hmp : 0 < m := Finset.prod_pos fun w' hw' => by
    have := norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hw').symm); linarith
  have hMp : 0 < M := Finset.prod_pos fun w' _ => by have := norm_nonneg (w - w'); linarith
  set A := M ^ (4 * β) * (m⁻¹) ^ 2 with hA
  refine ⟨ball w η, ball_mem_nhds w hηp, ?_⟩
  have hg : IntegrableOn (fun z : ℂ => A * ‖z - w‖ ^ (4 * β - 2)) (ball w η) :=
    (integrableOn_norm_sub_rpow_ball w (4 * β - 2) (by linarith) η hηp).const_mul A
  refine hg.mono' ?_ ?_
  · exact (integrand_measurable Γ₀ β).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun z hz => ?_)
    have hW0 := cylWeight_nonneg Γ₀ z
    have hI0 : 0 ≤ integrand Γ₀ β z := by
      unfold integrand
      exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hW0 _) _) (pow_nonneg (inv_nonneg.2 hW0) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hI0]
    have hAp : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hMp.le _) (pow_nonneg (inv_nonneg.2 hmp.le) _)
    by_cases hzw : z = w
    · subst hzw
      have h0 : cylWeight Γ₀ z = 0 := by
        unfold cylWeight
        exact Finset.prod_eq_zero hw (by simp)
      unfold integrand
      rw [h0, Real.zero_rpow hβ.ne', inv_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg hAp (Real.rpow_nonneg (norm_nonneg _) _)
    have hx : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
    have hzd : dist z w < η := hz
    have hzη₀ : dist z w < η₀ := hzd.trans_le (min_le_left _ _)
    have hz1 : ‖z - w‖ < 1 := by rw [← dist_eq_norm]; exact hzd.trans_le (min_le_right _ _)
    set P := ∏ w' ∈ Γ₀.erase w, ‖z - w'‖ with hP
    have hsplit : cylWeight Γ₀ z = ‖z - w‖ * P := by
      unfold cylWeight
      rw [hP]
      exact (Finset.mul_prod_erase Γ₀ (fun w' => ‖z - w'‖) hw).symm
    have hmP : m ≤ P := Finset.prod_le_prod (fun w' _ => by have := norm_nonneg (w - w'); linarith)
      (fun w' hw' => (hηb hzη₀ w' hw').le)
    have hPM : P ≤ M := by
      refine Finset.prod_le_prod (fun w' _ => norm_nonneg _) (fun w' _ => ?_)
      calc ‖z - w'‖ = ‖(z - w) + (w - w')‖ := by congr 1; ring
        _ ≤ ‖z - w‖ + ‖w - w'‖ := norm_add_le _ _
        _ ≤ ‖w - w'‖ + 1 := by linarith
    have hPp : 0 < P := hmp.trans_le hmP
    unfold integrand
    rw [← Real.rpow_mul hW0, hsplit]
    have h1 : (‖z - w‖ * P) ^ (β * 4) ≤ ‖z - w‖ ^ (4 * β) * M ^ (4 * β) := by
      rw [← Real.mul_rpow hx.le hMp.le, mul_comm β 4]
      exact Real.rpow_le_rpow (mul_nonneg hx.le hPp.le)
        (mul_le_mul_of_nonneg_left hPM hx.le) (by linarith)
    have h2 : (‖z - w‖ * P)⁻¹ ^ 2 ≤ (‖z - w‖⁻¹) ^ 2 * (m⁻¹) ^ 2 := by
      rw [← mul_pow, ← mul_inv]
      refine pow_le_pow_left₀ (inv_nonneg.2 (mul_nonneg hx.le hPp.le)) ?_ 2
      exact inv_anti₀ (mul_pos hx hmp) (mul_le_mul_of_nonneg_left hmP hx.le)
    have h3 : ‖z - w‖ ^ (4 * β - 2) = ‖z - w‖ ^ (4 * β) * (‖z - w‖⁻¹) ^ 2 := by
      rw [Real.rpow_sub hx, inv_pow, div_eq_mul_inv]
      norm_cast
    calc (‖z - w‖ * P) ^ (β * 4) * (‖z - w‖ * P)⁻¹ ^ 2
        ≤ (‖z - w‖ ^ (4 * β) * M ^ (4 * β)) * ((‖z - w‖⁻¹) ^ 2 * (m⁻¹) ^ 2) :=
          mul_le_mul h1 h2 (pow_nonneg (inv_nonneg.2 (mul_nonneg hx.le hPp.le)) _)
            (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hMp.le _))
      _ = A * ‖z - w‖ ^ (4 * β - 2) := by rw [h3, hA]; ring

lemma integrand_locallyIntegrable (Γ₀ : Finset ℂ) (β : ℝ) (hβ : 0 < β) :
    LocallyIntegrable (integrand Γ₀ β) := by
  intro x
  by_cases hx : x ∈ (Γ₀ : Set ℂ)
  · exact integrableAtFilter_puncture Γ₀ β hβ hx
  · have hU : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
    obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨closedBall x (ρ / 2), closedBall_mem_nhds x (by linarith), ?_⟩
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun z hz => ?_
    have hzU : z ∈ (Γ₀ : Set ℂ)ᶜ := hρs (lt_of_le_of_lt (mem_closedBall.1 hz) (by linarith))
    exact (integrand_continuousAt Γ₀ β hβ hzU).continuousWithinAt

theorem memLp_cylWeight_rpow_aux (Γ₀ : Finset ℂ) (β : ℝ) (hβ : 0 < β) :
    MemLp (fun z => cylWeight Γ₀ z ^ β) 4 (cylDiskMeasure Γ₀) := by
  have hc := cylWeight_continuous Γ₀
  have hf : AEStronglyMeasurable (fun z => cylWeight Γ₀ z ^ β) (cylDiskMeasure Γ₀) :=
    (hc.rpow_const fun _ => Or.inr hβ.le).aestronglyMeasurable
  refine (integrable_norm_rpow_iff hf (by norm_num) (by norm_num)).1 ?_
  have hdm : Measurable fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) :=
    ((hc.measurable.inv).pow_const 2).ennreal_ofReal
  unfold cylDiskMeasure
  rw [integrable_withDensity_iff hdm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hI : IntegrableOn (integrand Γ₀ β) (ball (0 : ℂ) 1) :=
    ((integrand_locallyIntegrable Γ₀ β hβ).integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  refine hI.congr_fun (fun z _ => ?_) measurableSet_ball
  have hW0 := cylWeight_nonneg Γ₀ z
  unfold integrand
  rw [ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.2 hW0) _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hW0 _)]
  norm_num

end EBW

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ENNReal

theorem solution (Γ₀ : Finset ℂ) (β : ℝ) (hβ : 0 < β) :
    MemLp (fun z => cylWeight Γ₀ z ^ β) 4 (cylDiskMeasure Γ₀) :=
  FiniteEnergyPlane.EBW.memLp_cylWeight_rpow_aux Γ₀ β hβ
