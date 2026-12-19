-- Prove2me | solution 1 for FiniteEnergyPlane.exists_cutoff_cylWeight_iteratedFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T08:16:57.240682+00:00
-- url     : https://prove2.me/submissions/fdbe9700-b8b5-4122-bd78-310e43e9c5ce

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Bounds



/-!
# W child: cutoffs at the punctures with bounded weighted derivative
-/

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

namespace WCut

/-- `cylWeight² = ∏ ‖z - ζ‖²`. -/
noncomputable def W2 (Γ₀ : Finset ℂ) (z : ℂ) : ℝ := ∏ ζ ∈ Γ₀, ‖z - ζ‖ ^ 2

lemma W2_eq (Γ₀ : Finset ℂ) (z : ℂ) : W2 Γ₀ z = cylWeight Γ₀ z ^ 2 := by
  simp [W2, cylWeight, Finset.prod_pow]

lemma contDiff_W2 (Γ₀ : Finset ℂ) {n : WithTop ℕ∞} : ContDiff ℝ n (W2 Γ₀) := by
  unfold W2
  exact contDiff_prod fun ζ _ => (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

lemma continuous_W2 (Γ₀ : Finset ℂ) : Continuous (W2 Γ₀) :=
  (contDiff_W2 Γ₀ (n := 0)).continuous

lemma W2_pos {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ Γ₀) : 0 < W2 Γ₀ z := by
  unfold W2
  refine Finset.prod_pos fun ζ hζ => ?_
  have : z - ζ ≠ 0 := sub_ne_zero.2 (fun h => hz (h ▸ hζ))
  positivity

lemma W2_eq_zero {Γ₀ : Finset ℂ} {ζ : ℂ} (hζ : ζ ∈ Γ₀) : W2 Γ₀ ζ = 0 := by
  unfold W2
  exact Finset.prod_eq_zero hζ (by simp)

lemma hasFDerivAt_W2 (Γ₀ : Finset ℂ) (z : ℂ) :
    HasFDerivAt (W2 Γ₀)
      (∑ ζ ∈ Γ₀, (∏ η ∈ Γ₀.erase ζ, ‖z - η‖ ^ 2) •
        (2 • (innerSL ℝ (z - ζ)).comp (ContinuousLinearMap.id ℝ ℂ))) z := by
  classical
  have := HasFDerivAt.finsetProd (u := Γ₀) (g := fun ζ z => ‖z - ζ‖ ^ 2) (x := z)
    (fun ζ _ => ((hasFDerivAt_id z).sub_const ζ).norm_sq)
  exact this

lemma norm_fderiv_W2_le (Γ₀ : Finset ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ (W2 Γ₀) z‖ ≤
      2 * cylWeight Γ₀ z * ∑ ζ ∈ Γ₀, ∏ η ∈ Γ₀.erase ζ, (1 + ‖η‖) := by
  classical
  rw [(hasFDerivAt_W2 Γ₀ z).fderiv, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ζ hζ => ?_)
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hP : 0 ≤ ∏ η ∈ Γ₀.erase ζ, ‖z - η‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hw : cylWeight Γ₀ z = ‖z - ζ‖ * ∏ η ∈ Γ₀.erase ζ, ‖z - η‖ :=
    (Finset.mul_prod_erase Γ₀ (fun η => ‖z - η‖) hζ).symm
  have hle : ∏ η ∈ Γ₀.erase ζ, ‖z - η‖ ≤ ∏ η ∈ Γ₀.erase ζ, (1 + ‖η‖) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun η _ =>
      (norm_sub_le _ _).trans (by linarith)
  have hop : ‖(2 : ℕ) • (innerSL ℝ (z - ζ)).comp (ContinuousLinearMap.id ℝ ℂ)‖ ≤
      2 * ‖z - ζ‖ := by
    rw [ContinuousLinearMap.comp_id]
    refine norm_nsmul_le.trans ?_
    rw [innerSL_apply_norm]
    norm_num
  calc ‖(∏ η ∈ Γ₀.erase ζ, ‖z - η‖ ^ 2) •
        ((2 : ℕ) • (innerSL ℝ (z - ζ)).comp (ContinuousLinearMap.id ℝ ℂ))‖
      ≤ (∏ η ∈ Γ₀.erase ζ, ‖z - η‖ ^ 2) * (2 * ‖z - ζ‖) := by
        rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
        exact mul_le_mul_of_nonneg_left hop (Finset.prod_nonneg fun _ _ => by positivity)
    _ = 2 * cylWeight Γ₀ z * ∏ η ∈ Γ₀.erase ζ, ‖z - η‖ := by
        rw [hw, Finset.prod_pow]; ring
    _ ≤ 2 * cylWeight Γ₀ z * ∏ η ∈ Γ₀.erase ζ, (1 + ‖η‖) :=
        mul_le_mul_of_nonneg_left hle (by
          have : 0 ≤ cylWeight Γ₀ z := Finset.prod_nonneg fun _ _ => norm_nonneg _
          positivity)

lemma exists_deriv_bound : ∃ M, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn

end WCut

open WCut in
theorem exists_cutoff_cylWeight_aux (Γ₀ : Finset ℂ) :
    ∃ (χ : ℕ → ℂ → ℝ) (C : ℝ),
      (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k z, 0 ≤ χ k z ∧ χ k z ≤ 1) ∧
      (∀ k, ∃ r > 0, ∀ z : ℂ, (∃ ζ ∈ Γ₀, ‖z - ζ‖ < r) → χ k z = 0) ∧
      (∀ z : ℂ, z ∉ Γ₀ → ∀ᶠ k in atTop, χ k =ᶠ[𝓝 z] fun _ => 1) ∧
      ∀ k, ∀ z ∈ ball (0 : ℂ) 1, cylWeight Γ₀ z * ‖fderiv ℝ (χ k) z‖ ≤ C := by
  obtain ⟨M, hM⟩ := exists_deriv_bound
  set S := ∑ ζ ∈ Γ₀, ∏ η ∈ Γ₀.erase ζ, (1 + ‖η‖)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨fun k z => Real.smoothTransition ((k : ℝ) * W2 Γ₀ z - 1), 4 * |M| * S,
    fun k => Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_W2 Γ₀)).sub contDiff_const),
    fun k z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_, ?_⟩
  · -- vanishing near the punctures
    intro k
    have hU : IsOpen {z : ℂ | (k : ℝ) * W2 Γ₀ z < 1} :=
      isOpen_lt (continuous_const.mul (continuous_W2 Γ₀)) continuous_const
    have hsub : (Γ₀ : Set ℂ) ⊆ {z : ℂ | (k : ℝ) * W2 Γ₀ z < 1} := fun ζ hζ => by
      simp [W2_eq_zero (Finset.mem_coe.1 hζ)]
    obtain ⟨r, hr, hth⟩ := (Γ₀.finite_toSet.isCompact).exists_thickening_subset_open hU hsub
    refine ⟨r, hr, fun z ⟨ζ, hζ, hz⟩ => ?_⟩
    have : z ∈ thickening r (Γ₀ : Set ℂ) :=
      mem_thickening_iff.2 ⟨ζ, hζ, by rwa [dist_eq_norm]⟩
    have h := hth this
    simp only [Set.mem_setOf_eq] at h
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · -- eventually one near any non-puncture
    intro z hz
    have hpos := W2_pos hz
    have hev : ∀ᶠ y in 𝓝 z, W2 Γ₀ z / 2 < W2 Γ₀ y :=
      continuousAt_const.eventually_lt (continuous_W2 Γ₀).continuousAt (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / W2 Γ₀ z)
    filter_upwards [eventually_ge_atTop N] with k hk
    filter_upwards [hev] with y hy
    refine Real.smoothTransition.one_of_one_le ?_
    have hk' : (4 / W2 Γ₀ z) ≤ k := hN.le.trans (by exact_mod_cast hk)
    have h1 : 4 ≤ (k : ℝ) * W2 Γ₀ z := by
      rwa [div_le_iff₀ hpos] at hk'
    nlinarith
  · -- weighted derivative bound
    intro k z hz
    have hw0 : 0 ≤ cylWeight Γ₀ z := Finset.prod_nonneg fun _ _ => norm_nonneg _
    by_cases hbig : 2 < (k : ℝ) * W2 Γ₀ z
    · have hloc : (fun y => Real.smoothTransition ((k : ℝ) * W2 Γ₀ y - 1)) =ᶠ[𝓝 z]
          fun _ => (1 : ℝ) := by
        have : ∀ᶠ y in 𝓝 z, 2 < (k : ℝ) * W2 Γ₀ y :=
          continuousAt_const.eventually_lt
            ((continuous_const.mul (continuous_W2 Γ₀)).continuousAt (x := z)) hbig
        filter_upwards [this] with y hy
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [hloc.fderiv_eq, fderiv_const_apply, norm_zero, mul_zero]
      positivity
    · push_neg at hbig
      have hW2 : 0 ≤ W2 Γ₀ z := by rw [W2_eq]; positivity
      have hkW : 0 ≤ (k : ℝ) * W2 Γ₀ z := by positivity
      have hd : HasFDerivAt (fun y => Real.smoothTransition ((k : ℝ) * W2 Γ₀ y - 1))
          (deriv Real.smoothTransition ((k : ℝ) * W2 Γ₀ z - 1) •
            ((k : ℝ) • fderiv ℝ (W2 Γ₀) z)) z :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt z
          ((((contDiff_W2 Γ₀ (n := 1)).differentiable one_ne_zero z).hasFDerivAt.const_mul (k : ℝ)).sub_const 1)
      rw [hd.fderiv, norm_smul, norm_smul]
      have hMt := hM ((k : ℝ) * W2 Γ₀ z - 1) ⟨by linarith, by linarith⟩
      have hF := norm_fderiv_W2_le Γ₀ hz
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [Real.norm_of_nonneg hk0]
      calc cylWeight Γ₀ z * (‖deriv Real.smoothTransition ((k : ℝ) * W2 Γ₀ z - 1)‖ *
            ((k : ℝ) * ‖fderiv ℝ (W2 Γ₀) z‖))
          ≤ cylWeight Γ₀ z * (|M| * ((k : ℝ) * (2 * cylWeight Γ₀ z * S))) := by
            gcongr
            exact hMt.trans (le_abs_self M)
        _ = 2 * |M| * S * ((k : ℝ) * W2 Γ₀ z) := by rw [W2_eq]; ring
        _ ≤ 2 * |M| * S * 2 := by gcongr
        _ = 4 * |M| * S := by ring

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff Nat

open WCut in
theorem exists_cutoff_cylWeight_iteratedFDeriv_aux (Γ₀ : Finset ℂ) :
    ∃ χ : ℕ → ℂ → ℝ,
      (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k z, 0 ≤ χ k z ∧ χ k z ≤ 1) ∧
      (∀ k, ∃ r > 0, ∀ z : ℂ, (∃ ζ ∈ Γ₀, ‖z - ζ‖ < r) → χ k z = 0) ∧
      (∀ z : ℂ, z ∉ Γ₀ → ∀ᶠ k in atTop, χ k =ᶠ[𝓝 z] fun _ => 1) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
        cylWeight Γ₀ z ^ n * ‖iteratedFDeriv ℝ n (χ k) z‖ ≤ C := by
  classical
  have hst : ∀ m : ℕ∞, ContDiff ℝ m fun t : ℝ => Real.smoothTransition (t - 1) := fun m =>
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun k z => Real.smoothTransition ((k : ℝ) • W2 Γ₀ z - 1),
    fun k => (hst ⊤).comp ((contDiff_W2 Γ₀).const_smul (k : ℝ)),
    fun k z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_, ?_⟩
  · intro k
    have hU : IsOpen {z : ℂ | (k : ℝ) * W2 Γ₀ z < 1} :=
      isOpen_lt (continuous_const.mul (continuous_W2 Γ₀)) continuous_const
    have hsub : (Γ₀ : Set ℂ) ⊆ {z : ℂ | (k : ℝ) * W2 Γ₀ z < 1} := fun ζ hζ => by
      simp [W2_eq_zero (Finset.mem_coe.1 hζ)]
    obtain ⟨r, hr, hth⟩ := (Γ₀.finite_toSet.isCompact).exists_thickening_subset_open hU hsub
    refine ⟨r, hr, fun z ⟨ζ, hζ, hz⟩ => ?_⟩
    have h := hth (mem_thickening_iff.2 ⟨ζ, hζ, by rwa [dist_eq_norm]⟩ : z ∈ thickening r (Γ₀ : Set ℂ))
    simp only [Set.mem_setOf_eq] at h
    exact Real.smoothTransition.zero_of_nonpos (by rw [smul_eq_mul]; linarith)
  · intro z hz
    have hpos := W2_pos hz
    have hev : ∀ᶠ y in 𝓝 z, W2 Γ₀ z / 2 < W2 Γ₀ y :=
      continuousAt_const.eventually_lt (continuous_W2 Γ₀).continuousAt (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / W2 Γ₀ z)
    filter_upwards [eventually_ge_atTop N] with k hk
    filter_upwards [hev] with y hy
    refine Real.smoothTransition.one_of_one_le ?_
    have hk' : (4 / W2 Γ₀ z) ≤ k := hN.le.trans (by exact_mod_cast hk)
    rw [div_le_iff₀ hpos] at hk'
    rw [smul_eq_mul]
    nlinarith
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, fun k z _ => ?_⟩
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hA : ∀ i : ℕ, ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) 2,
        ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.smoothTransition (t - 1)) t‖ ≤ M := fun i =>
      isCompact_Icc.exists_bound_of_continuousOn
        ((hst i).continuous_iteratedFDeriv le_rfl).continuousOn
    choose M hM using hA
    have hB : ∀ i : ℕ, ∃ N, ∀ z ∈ closedBall (0 : ℂ) 1, ‖iteratedFDeriv ℝ i (W2 Γ₀) z‖ ≤ N := fun i =>
      (isCompact_closedBall _ _).exists_bound_of_continuousOn
        ((contDiff_W2 Γ₀ (n := (i : ℕ∞))).continuous_iteratedFDeriv le_rfl).continuousOn
    choose N hN using hB
    obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (f := cylWeight Γ₀) (continuous_finset_prod _ fun _ _ =>
        (continuous_id.sub continuous_const).norm).continuousOn
    set L := max 1 L₀
    set S := ∑ ζ ∈ Γ₀, ∏ η ∈ Γ₀.erase ζ, (1 + ‖η‖) with hSdef
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    set N' := ∑ i ∈ Finset.range (n + 1), |N i|
    set M' := ∑ i ∈ Finset.range (n + 1), |M i|
    have hN'0 : 0 ≤ N' := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hM'0 : 0 ≤ M' := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hL1 : 1 ≤ L := le_max_left _ _
    set B := 1 + 4 * S + 2 * N' * L ^ n with hBdef
    have hB1 : 1 ≤ B := by have : 0 ≤ 2 * N' * L ^ n := by positivity
                           linarith
    refine ⟨1 + n ! * M' * B ^ n, fun k z hz => ?_⟩
    have hw0 : 0 ≤ cylWeight Γ₀ z := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hCpos : 0 ≤ 1 + (n ! : ℝ) * M' * B ^ n := by positivity
    by_cases hbig : 2 < (k : ℝ) * W2 Γ₀ z
    · have hloc : (fun y => Real.smoothTransition ((k : ℝ) • W2 Γ₀ y - 1)) =ᶠ[𝓝 z]
          fun _ => (1 : ℝ) := by
        have : ∀ᶠ y in 𝓝 z, 2 < (k : ℝ) * W2 Γ₀ y :=
          continuousAt_const.eventually_lt
            ((continuous_const.mul (continuous_W2 Γ₀)).continuousAt (x := z)) hbig
        filter_upwards [this] with y hy
        exact Real.smoothTransition.one_of_one_le (by rw [smul_eq_mul]; linarith)
      rw [(hloc.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_const_of_ne hn.ne']
      simpa using hCpos
    push_neg at hbig
    rcases hw0.eq_or_lt with hw | hw
    · rw [← hw, zero_pow hn.ne', zero_mul]; exact hCpos
    have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    set w := cylWeight Γ₀ z with hwdef
    have hwL : w ≤ L := ((le_abs_self _).trans (hL₀ z hzc)).trans (le_max_right _ _)
    have hk2 : (k : ℝ) * w ^ 2 ≤ 2 := by rwa [W2_eq] at hbig
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun y => (k : ℝ) • W2 Γ₀ y) z‖ ≤
        (B / w) ^ i := by
      intro i hi hin
      have e : iteratedFDeriv ℝ i (fun y => (k : ℝ) • W2 Γ₀ y) z =
          (k : ℝ) • iteratedFDeriv ℝ i (W2 Γ₀) z := by
        show iteratedFDeriv ℝ i ((k : ℝ) • W2 Γ₀) z = _
        exact iteratedFDeriv_const_smul_apply (contDiff_W2 Γ₀ (n := (i : ℕ∞))).contDiffAt
      rw [e, norm_smul, Real.norm_of_nonneg hk0, div_pow, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (le_self_pow₀ hB1 (by omega : i ≠ 0))
      rcases Nat.lt_or_ge i 2 with h | h
      · obtain rfl : i = 1 := by omega
        rw [norm_iteratedFDeriv_one, pow_one]
        have hF := norm_fderiv_W2_le Γ₀ hz
        calc (k : ℝ) * ‖fderiv ℝ (W2 Γ₀) z‖ * w ≤ k * (2 * w * S) * w := by gcongr
          _ = 2 * S * (k * w ^ 2) := by ring
          _ ≤ 2 * S * 2 := by gcongr
          _ ≤ B := by
            have : 0 ≤ 2 * N' * L ^ n := by positivity
            linarith
      · have hNi : ‖iteratedFDeriv ℝ i (W2 Γ₀) z‖ ≤ N' := (hN i z hzc).trans ((le_abs_self _).trans
          (Finset.single_le_sum (f := fun i => |N i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (by omega))))
        calc (k : ℝ) * ‖iteratedFDeriv ℝ i (W2 Γ₀) z‖ * w ^ i ≤ k * N' * w ^ i := by gcongr
          _ = N' * (k * w ^ 2) * w ^ (i - 2) := by
            rw [show w ^ i = w ^ 2 * w ^ (i - 2) by rw [← pow_add]; congr 1; omega]; ring
          _ ≤ N' * 2 * L ^ (i - 2) := by gcongr
          _ ≤ N' * 2 * L ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
          _ ≤ B := by linarith
    have hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.smoothTransition (t - 1))
        ((k : ℝ) • W2 Γ₀ z)‖ ≤ M' := fun i hi =>
      (hM i _ ⟨by show 0 ≤ (k : ℝ) * W2 Γ₀ z; rw [W2_eq]; positivity, hbig⟩).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))))
    have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := fun t : ℝ => Real.smoothTransition (t - 1))
      (f := fun y => (k : ℝ) • W2 Γ₀ y) (n := n) (N := (n : ℕ∞)) (hst n)
      ((contDiff_W2 Γ₀).const_smul (k : ℝ)) le_rfl z hC hD
    calc w ^ n * ‖iteratedFDeriv ℝ n (fun z => Real.smoothTransition ((k : ℝ) • W2 Γ₀ z - 1)) z‖
        ≤ w ^ n * (n ! * M' * (B / w) ^ n) := by gcongr; exact h
      _ = n ! * M' * B ^ n := by rw [div_pow]; field_simp
      _ ≤ _ := by linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

theorem solution (Γ₀ : Finset ℂ) :
    ∃ χ : ℕ → ℂ → ℝ,
      (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k z, 0 ≤ χ k z ∧ χ k z ≤ 1) ∧
      (∀ k, ∃ r > 0, ∀ z : ℂ, (∃ ζ ∈ Γ₀, ‖z - ζ‖ < r) → χ k z = 0) ∧
      (∀ z : ℂ, z ∉ Γ₀ → ∀ᶠ k in atTop, χ k =ᶠ[𝓝 z] fun _ => 1) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
        cylWeight Γ₀ z ^ n * ‖iteratedFDeriv ℝ n (χ k) z‖ ≤ C :=
  exists_cutoff_cylWeight_iteratedFDeriv_aux Γ₀
