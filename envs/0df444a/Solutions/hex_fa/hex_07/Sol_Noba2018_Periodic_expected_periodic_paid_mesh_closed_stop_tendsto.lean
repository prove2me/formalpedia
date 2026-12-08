-- Prove2me | solution 1 for Noba2018.Periodic.expected_periodic_paid_mesh_closed_stop_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:58:19.172567+00:00
-- url     : https://prove2.me/submissions/21a7c730-f68d-4432-9bb4-7bd072a9569a

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_43.hex_38.Thm_Noba2018_Periodic_right_closed_cell_endpoints_tendsto
import Theorems.hex_97.hex_4e.Thm_Noba2018_Periodic_periodic_paid_mesh_closed_stop_tendsto
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_b5.hex_16.Thm_ProbabilityTheory_integrable_id_poissonMeasure

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem discounted_paid_mesh_domination
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x q : ℝ) (hq : 0 ≤ q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (w : ℝ → ℝ) (M : ℝ) (hM : ∀ y, ‖w y‖ ≤ M)
    (ω : Ω) (u : ℕ → ℝ≥0) (hu : Monotone u) (n : ℕ) (H : ℝ≥0) (hn : u n ≤ H)
    (gate : ℕ → Prop) :
    let U := fun t => reserve L x T a t ω
    let V := fun i => x+L.X (u (i+1)) ω-paid T a (u i) ω
    ‖∑ i ∈ Finset.range n, if gate i then Real.exp (-q*(u (i+1) : ℝ)) *
        (w (U (u (i+1)))-w (V i)) else 0‖ ≤ 2*M*(count T H ω : ℝ) := by
  dsimp only
  let c := fun t => count T t ω
  have hc := (count_path_geometry T ω (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2).1
  have hcm : Monotone c := by
    intro s t hst
    by_contra! h
    have H₁ : T (c t) ω ≤ s := (hc _ _).2 h
    exact Nat.lt_irrefl _ ((hc _ _).1 (H₁.trans hst))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have he (i : ℕ) :
      ‖if gate i then Real.exp (-q*(u (i+1) : ℝ)) *
        (w (reserve L x T a (u (i+1)) ω)-w (x+L.X (u (i+1)) ω-paid T a (u i) ω)) else 0‖ ≤
      2*M*((c (u (i+1)) : ℝ)-(c (u i) : ℝ)) := by
    have h := hcm (hu (Nat.le_succ i))
    have hnn : 0 ≤ (c (u (i+1)) : ℝ)-(c (u i) : ℝ) := sub_nonneg.mpr (by exact_mod_cast h)
    split
    · by_cases hEq : c (u i) = c (u (i+1))
      · have hPaid : paid T a (u (i+1)) ω = paid T a (u i) ω := by
          apply tsum_congr fun j => ?_
          simp only [hc, hEq, c]
        simp [reserve,riskProcess,hPaid,hEq]
      · have ht : c (u i) < c (u (i+1)) := lt_of_le_of_ne h hEq
        have hOne : (1 : ℝ) ≤ (c (u (i+1)) : ℝ)-(c (u i) : ℝ) := by
          have HH : (c (u i) : ℝ) + 1 ≤ (c (u (i+1)) : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt ht)
          linarith
        have hexp : ‖Real.exp (-q*(u (i+1) : ℝ))‖ ≤ 1 := by
          rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (u (i+1)).2
        rw [norm_mul]
        apply (mul_le_mul hexp ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _)))
          (norm_nonneg _) zero_le_one).trans
        simpa [two_mul] using mul_le_mul_of_nonneg_left hOne (show 0 ≤ 2*M by positivity)
    · simp [mul_nonneg (show 0 ≤ 2*M by positivity) hnn]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => he i)).trans
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (c (u i) : ℝ))]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans (by exact_mod_cast hcm hn))
    (by positivity)

theorem observation_count_real_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) (H : ℝ≥0) :
    Integrable (fun ω => (count T H ω : ℝ)) P := by
  let N := count T H
  have hm : Measurable N := (hT.2.2.2.2.1 H).mono (𝓕.le H) le_rfl
  have he : P.map N = poissonMeasure (Real.toNNReal r * H) := by
    have H' := hT.2.2.2.1.increment_poisson 0 H
    simpa only [zero_add,hT.2.2.2.1.start_zero,Nat.sub_zero,N] using H'
  have hi := integrable_id_poissonMeasure (Real.toNNReal r * H)
  rw [← he] at hi
  exact hi.comp_measurable hm

theorem stopped_mesh_row_eq_ceiling_sum
    (u : ℕ → ℝ≥0) (hu : Monotone u) (K : ℕ) (θ : ℝ≥0)
    (hθ : θ ≤ u K) (J : ℕ → ℝ) :
    (∑ i ∈ Finset.range K, if u i < θ then J i else 0) =
      ∑ i ∈ Finset.range (rightMeshIndex u θ ⟨K,hθ⟩), J i := by
  let k := rightMeshIndex u θ ⟨K,hθ⟩
  have hk : k ≤ K := rightMeshIndex_le _ _ _ hθ
  have hgate (i : ℕ) : u i < θ ↔ i < k := by
    constructor
    · intro hi
      by_contra! h
      exact (not_lt_of_ge ((rightMeshIndex_spec u θ ⟨K,hθ⟩).trans (hu h))) hi
    · exact rightMeshIndex_min _ _ _
  change _ = ∑ i ∈ Finset.range k, J i
  calc
    _ = ∑ i ∈ Finset.range k, if u i < θ then J i else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.2 hk)
      intro i hi hni
      exact if_neg (mt (hgate i).1 (fun h => hni (Finset.mem_range.2 h)))
    _ = _ := Finset.sum_congr rfl fun i hi => if_pos ((hgate i).2 (Finset.mem_range.1 hi))

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x q : ℝ) (hq : 0 ≤ q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (ha : Adapted 𝓕 (paid T a))
    (w : ℝ → ℝ) (hw : Continuous w) (M : ℝ) (hM : ∀ y, ‖w y‖ ≤ M)
    (θ : Ω → ℝ≥0) (hθ : Measurable θ) (H : ℝ≥0) (hH : ∀ ω, θ ω ≤ H)
    (u : ℕ → ℕ → ℝ≥0) (K : ℕ → ℕ) (hCover : ∀ m, u m (K m) = H)
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0)) (hWidth : ∀ m i, u m (i+1) ≤ u m i+Δ m) :
    let U := reserve L x T a
    let V := fun m i ω => x+L.X (u m (i+1)) ω-paid T a (u m i) ω
    let J := fun m i ω => Real.exp (-q*(u m (i+1) : ℝ)) *
      (w (U (u m (i+1)) ω)-w (V m i ω))
    let Z := fun n ω => Real.exp (-q*(T n ω : ℝ)) *
      (w (available L x T a n ω-a n ω)-w (available L x T a n ω))
    (∀ m, Integrable (fun ω => ∑ i ∈ Finset.range (K m),
      if u m i < θ ω then J m i ω else 0) P) ∧
    Tendsto (fun m => ∫ ω, ∑ i ∈ Finset.range (K m),
      if u m i < θ ω then J m i ω else 0 ∂P) atTop
      (𝓝 (∫ ω, ∑ j ∈ Finset.range (count T (θ ω) ω), Z j ω ∂P)) := by
  dsimp only
  let U := reserve L x T a
  let V := fun m i ω => x+L.X (u m (i+1)) ω-paid T a (u m i) ω
  let J := fun m i ω => Real.exp (-q*(u m (i+1) : ℝ)) *
    (w (U (u m (i+1)) ω)-w (V m i ω))
  let Z := fun n ω => Real.exp (-q*(T n ω : ℝ)) *
    (w (available L x T a n ω-a n ω)-w (available L x T a n ω))
  let S := fun m ω => ∑ i ∈ Finset.range (K m), if u m i < θ ω then J m i ω else 0
  let B := fun ω => 2*M*(count T H ω : ℝ)
  change (∀ m, Integrable (S m) P) ∧ Tendsto (fun m => ∫ ω, S m ω ∂P) atTop _
  have hX (t : ℝ≥0) : Measurable (L.X t) := (L.adapted t).mono (𝓕.le t) le_rfl
  have hD (t : ℝ≥0) : Measurable (paid T a t) := (ha t).mono (𝓕.le t) le_rfl
  have hU (t : ℝ≥0) : Measurable (U t) := (measurable_const.add (hX t)).sub (hD t)
  have hmeas (m : ℕ) : Measurable (S m) := by
    apply Finset.measurable_sum
    intro i hi
    have hV : Measurable (V m i) := (measurable_const.add (hX _)).sub (hD _)
    exact (measurable_const.mul ((hw.measurable.comp (hU _)).sub
      (hw.measurable.comp hV))).ite (measurableSet_lt measurable_const hθ) measurable_const
  have hB : Integrable B P := (observation_count_real_integrable L r T hT H).const_mul _
  have hDom (m : ℕ) (ω : Ω) : ‖S m ω‖ ≤ B ω :=
    discounted_paid_mesh_domination L r x q hq T hT a w M hM ω (u m) (hu m).monotone
      (K m) H (hCover m).le (fun i => u m i < θ ω)
  refine ⟨fun m => hB.mono' (hmeas m).aestronglyMeasurable (ae_of_all _ (hDom m)),?_⟩
  apply tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun m => (hmeas m).aestronglyMeasurable)
    (Eventually.of_forall fun m => ae_of_all _ (hDom m)) hB
  filter_upwards with ω
  have hh (m : ℕ) : θ ω ≤ u m (K m) := (hH ω).trans_eq (hCover m).symm
  have hl := periodic_paid_mesh_closed_stop_tendsto L r x q T hT a w hw ω (θ ω)
    u K hh hu hu0 Δ hΔ hWidth
  have he (m : ℕ) : S m ω = ∑ i ∈ Finset.range
      (rightMeshIndex (u m) (θ ω) ⟨K m,hh m⟩), J m i ω :=
    stopped_mesh_row_eq_ceiling_sum (u m) (hu m).monotone (K m) (θ ω) (hh m) (fun i => J m i ω)
  exact hl.congr (fun m => (he m).symm)
