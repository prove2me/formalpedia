-- Prove2me | solution 1 for FractionalTorusHeatTrace.time_fractional_mittag_leffler_scale_split
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T14:55:12.614286+00:00
-- url     : https://prove2.me/submissions/a9c4d382-e9a5-4c1f-80fc-ecdfc123d9e7

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_29.hex_dd.Thm_FractionalTorusHeatTrace_mainardiWright_eq_subordinator_pushforward_and_bound
import Theorems.hex_e7.hex_1f.Thm_FractionalTorusHeatTrace_mittagLeffler_subtracted_laplace_representation
import Theorems.hex_d2.hex_87.Thm_FractionalTorusHeatTrace_fractionalHeatTrace_sub_one_uniform_bound
import Theorems.hex_92.hex_52.Thm_FractionalTorusHeatTrace_dualLattice_isZLattice_and_lmin_pos
import Theorems.hex_6b.hex_58.Thm_FractionalTorusHeatTrace_epsteinZeta_summable_and_bound
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- Any full-rank `ℤ`-lattice in `ℝ^d` is countable. -/
private lemma countable_of_isZLattice_M9 {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] : Countable L := by
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  exact (Module.Free.chooseBasis ℤ L).equivFun.toEquiv.countable_iff.mpr inferInstance

/-- Exact Gamma `lintegral` and Bochner integral for `r ↦ r^K * exp (-y * r)` on `(0, ∞)`. -/
private lemma integral_pow_mul_exp_neg_mul_Ioi_M9 (K : ℕ) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun r : ℝ => r ^ K * Real.exp (-y * r)) (Set.Ioi 0) volume ∧
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ K * Real.exp (-y * r)) =
      ENNReal.ofReal ((K.factorial : ℝ) * y ^ (-((K : ℝ) + 1))) ∧
    ∫ r in Set.Ioi (0 : ℝ), r ^ K * Real.exp (-y * r) =
      (K.factorial : ℝ) * y ^ (-((K : ℝ) + 1)) := by
  -- Baseline `y = 1`: integrability and `lintegral` via `Real.Gamma_eq_integral`
  have hbase_int : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ K) (Set.Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x) * x ^ K) volume :=
      ((Real.continuous_exp.comp continuous_neg).mul (continuous_pow K)).aestronglyMeasurable
    have hIoc : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ K) (Set.Ioc 0 1) volume :=
      (((Real.continuous_exp.comp continuous_neg).mul
        (continuous_pow K)).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ K) (Set.Ioi 1) volume := by
      have hdom : IntegrableOn (fun x : ℝ => ((K + 2).factorial : ℝ) * x ^ (-2 : ℝ))
          (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
          ((K + 2).factorial : ℝ)
      refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos (-x)).le (pow_nonneg hx0.le K))]
      have hexp_ge : x ^ (K + 2) / ((K + 2).factorial : ℝ) ≤ Real.exp x := by
        have hsum := Real.sum_le_exp_of_nonneg hx0.le (K + 3)
        have hterm := Finset.single_le_sum
          (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
          (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg i.factorial))
          (Finset.mem_range.mpr (Nat.lt_succ_self (K + 2)))
        exact hterm.trans hsum
      have hexp_le : Real.exp (-x) ≤ ((K + 2).factorial : ℝ) / x ^ (K + 2) := by
        rw [Real.exp_neg]
        have hpos : 0 < x ^ (K + 2) / ((K + 2).factorial : ℝ) :=
          div_pos (pow_pos hx0 (K + 2)) (Nat.cast_pos.mpr (Nat.factorial_pos (K + 2)))
        simpa [inv_div] using inv_anti₀ hpos hexp_ge
      have hratio : x ^ K / x ^ (K + 2) = x ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast x K, ← Real.rpow_natCast x (K + 2), ← Real.rpow_sub hx0]
        congr 1; push_cast; ring
      calc
        Real.exp (-x) * x ^ K
            ≤ (((K + 2).factorial : ℝ) / x ^ (K + 2)) * x ^ K :=
              mul_le_mul_of_nonneg_right hexp_le (pow_nonneg hx0.le K)
        _ = ((K + 2).factorial : ℝ) * (x ^ K / x ^ (K + 2)) := by ring
        _ = ((K + 2).factorial : ℝ) * x ^ (-2 : ℝ) := by rw [hratio]
    rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
    exact hIoc.union hIoi
  have hbase_lint :
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ K) =
        ENNReal.ofReal (K.factorial : ℝ) := by
    have hΓ : Real.Gamma ((K : ℝ) + 1) = (K.factorial : ℝ) := Real.Gamma_nat_eq_factorial K
    have hΓ_int := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (K : ℝ) + 1)
    have hrew : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ K = (K.factorial : ℝ) := by
      rw [← hΓ, hΓ_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [show ((K : ℝ) + 1) - 1 = (K : ℝ) by ring, Real.rpow_natCast]
    rw [← hrew]
    exact (ofReal_integral_eq_lintegral_ofReal hbase_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
        have hx0 : 0 < x := hx
        exact mul_nonneg (Real.exp_pos (-x)).le (pow_nonneg hx0.le K))).symm
  -- Scale by `x = y * r`
  have himg : (fun r : ℝ => y * r) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr0 : 0 < r := hr
      exact mul_pos hy hr0
    · intro hx
      have hx0 : 0 < x := hx
      exact ⟨x / y, div_pos hx0 hy, mul_div_cancel₀ x hy.ne'⟩
  have hf' : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => y * u) y (Set.Ioi 0) r := by
    intro r _
    exact ((hasDerivAt_id r).const_mul y).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : Set.InjOn (fun r : ℝ => y * r) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => mul_left_cancel₀ hy.ne' h
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * x ^ K))
  rw [himg, hbase_lint] at hjac
  have hstep :
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal |y| * ENNReal.ofReal (Real.exp (-(y * r)) * (y * r) ^ K) =
      ENNReal.ofReal (y ^ (K + 1)) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ K * Real.exp (-y * r)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    have hr0 : 0 < r := hr
    dsimp only
    rw [abs_of_pos hy, ← ENNReal.ofReal_mul hy.le,
      ← ENNReal.ofReal_mul (pow_nonneg hy.le (K + 1)), mul_pow, pow_succ', neg_mul]
    congr 1; ring
  rw [hstep] at hjac
  have hlint :
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ K * Real.exp (-y * r)) =
        ENNReal.ofReal ((K.factorial : ℝ) * y ^ (-((K : ℝ) + 1))) := by
    have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (y ^ (-((K : ℝ) + 1))) * z) hjac.symm
    have hy_cancel : y ^ (-((K : ℝ) + 1)) * y ^ (K + 1) = 1 := by
      rw [← Real.rpow_natCast y (K + 1), ← Real.rpow_add hy]
      have hexp : -((K : ℝ) + 1) + ((K + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le (-((K : ℝ) + 1))),
      hy_cancel, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le (-((K : ℝ) + 1))), mul_comm] at hmul
    exact hmul
  have hnonneg : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ r ^ K * Real.exp (-y * r) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
      have hr0 : 0 < r := hr
      exact mul_nonneg (pow_nonneg hr0.le K) (Real.exp_pos (-y * r)).le
  have hint : IntegrableOn (fun r : ℝ => r ^ K * Real.exp (-y * r)) (Set.Ioi 0) volume := by
    refine ⟨((continuous_pow K).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlint]
    exact ENNReal.ofReal_lt_top
  have hval : ∫ r in Set.Ioi (0 : ℝ), r ^ K * Real.exp (-y * r) =
      (K.factorial : ℝ) * y ^ (-((K : ℝ) + 1)) := by
    have h := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [hlint] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg)
      (mul_nonneg (Nat.cast_nonneg K.factorial) (Real.rpow_nonneg hy.le (-((K : ℝ) + 1))))).mp h
  exact ⟨hint, hlint, hval⟩

theorem time_fractional_mittag_leffler_scale_split_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α β : ℝ) (hα0 : 0 < α) (hα2 : α ≤ 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let K := Nat.floor ((d : ℝ) / α)
    (∀ t : ℝ, 0 < t →
      Summable (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
        |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖|)) ∧
    (∀ t : ℝ, 0 < t →
      IntegrableOn (fun r : ℝ =>
        mainardiWrightRemainder β K r * (fractionalHeatTrace Λ α (r * t ^ β) - 1))
        (Set.Ioi 0) volume ∧
      mittagLefflerSubtractedTrace Λ α β t =
        ∫ r in Set.Ioi 0,
          mainardiWrightRemainder β K r * (fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ t : ℝ, 0 < t →
        ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
          |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖| ≤
          C₁ * t ^ (-β * ((K : ℝ) + 1)) * epsteinZeta (dualLattice Λ) (α * ((K : ℝ) + 1))) ∧
      (∀ (t r₀ : ℝ), 0 < t → 0 < r₀ →
        |mittagLefflerSubtractedTrace Λ α β t| ≤
          C₂ * (r₀ ^ (K + 1 : ℕ) + t ^ (-β * ((d : ℝ) / α)) * r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α)) +
          ∫ r in Set.Ici r₀,
            |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume)) := by
  dsimp only
  set K : ℕ := Nat.floor ((d : ℝ) / α)
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  have hK_gt : (d : ℝ) / α < (K : ℝ) + 1 := Nat.lt_floor_add_one ((d : ℝ) / α)
  have hαK_gt : (d : ℝ) < α * ((K : ℝ) + 1) := by
    have h1 := (div_lt_iff₀ hα0).mp hK_gt
    linarith
  have hexp_pos : 0 < (K : ℝ) + 1 - (d : ℝ) / α := sub_pos.mpr hK_gt
  -- Dual lattice structure, countability, and dual Epstein zeta summability
  obtain ⟨hdiscDual, hlatDual, _, _, _, _, _⟩ := dualLattice_isZLattice_and_lmin_pos d hd Λ
  have : DiscreteTopology (dualLattice Λ) := hdiscDual
  have : IsZLattice ℝ (dualLattice Λ) := hlatDual
  have : Countable (dualLattice Λ) := countable_of_isZLattice_M9 (dualLattice Λ)
  let ι := { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 }
  have : Countable ι := inferInstance
  obtain ⟨hsum_ζ, _, _⟩ :=
    epsteinZeta_summable_and_bound d hd (dualLattice Λ) (α * ((K : ℝ) + 1)) hαK_gt
  -- Pull Mainardi–Wright continuity & global remainder bound from 9A
  obtain ⟨hMW_cont, _, _, hR_all⟩ := mainardiWright_eq_subordinator_pushforward_and_bound β hβ0 hβ1
  obtain ⟨C_R, hCR_pos, hR_bound⟩ := hR_all K
  have hR_cont : Continuous (mainardiWrightRemainder β K) := by
    unfold mainardiWrightRemainder
    refine hMW_cont.sub (continuous_finsetSum (Finset.range K) fun n _ => ?_)
    exact ((continuous_neg.pow n).div_const _)
  -- Pull excited-mode expansion and uniform Weyl envelope from 9C
  obtain ⟨hZ_sum, hZ_sub1, ⟨A_W, B_W, hAW_pos, hBW_pos, hZ_bound⟩⟩ :=
    fractionalHeatTrace_sub_one_uniform_bound d hd Λ α hα0 hα2
  -- Define explicit uniform constants `C₁` and `C₂`
  let C₁ : ℝ := C_R * (K.factorial : ℝ) * (2 * Real.pi) ^ (-(α * ((K : ℝ) + 1)))
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁]
    have hKf : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
    have h2π : 0 < (2 * Real.pi) ^ (-(α * ((K : ℝ) + 1))) :=
      Real.rpow_pos_of_pos (by positivity) (-(α * ((K : ℝ) + 1)))
    positivity
  let C₂ : ℝ := max (C_R * A_W / ((K : ℝ) + 1)) (C_R * B_W / ((K : ℝ) + 1 - (d : ℝ) / α))
  have hC₂_pos : 0 < C₂ :=
    lt_of_lt_of_le (div_pos (mul_pos hCR_pos hAW_pos) (by positivity)) (le_max_left _ _)
  -- Pointwise spectral-term bound (proves Conclusions 1 & 3)
  have hterm_bound : ∀ (t : ℝ), 0 < t → ∀ k : ι,
      |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖| ≤
        (C₁ * t ^ (-β * ((K : ℝ) + 1))) *
          ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ (-(α * ((K : ℝ) + 1))) := by
    intro t ht k
    have hk_pos : 0 < ‖(k : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr k.2
    have htβ : 0 < t ^ β := Real.rpow_pos_of_pos ht β
    have h2π : 0 < 2 * Real.pi := by positivity
    let y : ℝ := t ^ β * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α
    have hy : 0 < y := mul_pos htβ (Real.rpow_pos_of_pos (mul_pos h2π hk_pos) α)
    obtain ⟨hInt_k, hEq_k⟩ := mittagLeffler_subtracted_laplace_representation β hβ0 hβ1 K y hy
    have hterm_eq : mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖ =
        ∫ r in Set.Ioi (0 : ℝ), mainardiWrightRemainder β K r * Real.exp (-y * r) := hEq_k
    have hpow_int := integral_pow_mul_exp_neg_mul_Ioi_M9 K y hy
    have h1 : |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖| ≤
        ∫ r in Set.Ioi (0 : ℝ), |mainardiWrightRemainder β K r * Real.exp (-y * r)| := by
      rw [hterm_eq]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun r : ℝ =>
          mainardiWrightRemainder β K r * Real.exp (-y * r))
    have h2 : ∫ r in Set.Ioi (0 : ℝ), |mainardiWrightRemainder β K r * Real.exp (-y * r)| ≤
        C_R * ((K.factorial : ℝ) * y ^ (-((K : ℝ) + 1))) := by
      rw [← hpow_int.2.2, ← integral_const_mul]
      refine integral_mono_ae (by simpa only [Real.norm_eq_abs] using hInt_k.norm)
        (hpow_int.1.const_mul C_R)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
      have hr0 : 0 < r := hr
      dsimp only
      rw [abs_mul, abs_of_pos (Real.exp_pos (-y * r))]
      have hb := mul_le_mul_of_nonneg_right (hR_bound r hr0) (Real.exp_pos (-y * r)).le
      linarith
    have hy_pow : y ^ (-((K : ℝ) + 1)) =
        t ^ (-β * ((K : ℝ) + 1)) * (2 * Real.pi) ^ (-(α * ((K : ℝ) + 1))) *
          ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ (-(α * ((K : ℝ) + 1))) := by
      dsimp [y]
      rw [Real.mul_rpow htβ.le (Real.rpow_nonneg (mul_pos h2π hk_pos).le α),
        ← Real.rpow_mul ht.le, show β * -((K : ℝ) + 1) = -β * ((K : ℝ) + 1) by ring,
        Real.mul_rpow h2π.le hk_pos.le,
        Real.mul_rpow (Real.rpow_nonneg h2π.le α) (Real.rpow_nonneg hk_pos.le α),
        ← Real.rpow_mul h2π.le, ← Real.rpow_mul hk_pos.le,
        show α * -((K : ℝ) + 1) = -(α * ((K : ℝ) + 1)) by ring]
      ring
    refine le_trans (le_trans h1 h2) ?_
    rw [hy_pow]
    dsimp [C₁]
    ring_nf
    exact le_rfl
  -- Conclusion 1: Absolute summability
  have hsum_abs : ∀ t : ℝ, 0 < t →
      Summable (fun k : ι =>
        |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖|) := fun t ht =>
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) (hterm_bound t ht)
      (hsum_ζ.mul_left (C₁ * t ^ (-β * ((K : ℝ) + 1))))
  -- Conclusion 3a: Uniform trace-norm bound
  have htrace_bound : ∀ t : ℝ, 0 < t →
      ∑' k : ι, |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖| ≤
        C₁ * t ^ (-β * ((K : ℝ) + 1)) * epsteinZeta (dualLattice Λ) (α * ((K : ℝ) + 1)) := by
    intro t ht
    rw [epsteinZeta, ← tsum_mul_left]
    exact hasSum_le (hterm_bound t ht) (hsum_abs t ht).hasSum
      (hsum_ζ.mul_left (C₁ * t ^ (-β * ((K : ℝ) + 1)))).hasSum
  -- Shared majorant integrability & Mainardi–Wright integral identity (Conclusions 2 & 3b)
  have hint_and_eq : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun r : ℝ =>
        |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1))
        (Set.Ioi 0) volume ∧
      IntegrableOn (fun r : ℝ =>
        mainardiWrightRemainder β K r * (fractionalHeatTrace Λ α (r * t ^ β) - 1))
        (Set.Ioi 0) volume ∧
      mittagLefflerSubtractedTrace Λ α β t =
        ∫ r in Set.Ioi 0,
          mainardiWrightRemainder β K r * (fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume := by
    intro t ht
    have htβ : 0 < t ^ β := Real.rpow_pos_of_pos ht β
    let y : ι → ℝ := fun k => t ^ β * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α
    have hy_pos : ∀ k : ι, 0 < y k := fun k =>
      mul_pos htβ (Real.rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr k.2)) α)
    let Z₁ : ℝ → ℝ := fun r => fractionalHeatTrace Λ α (r * t ^ β) - 1
    have hZ₁_sum : ∀ r ∈ Set.Ioi (0 : ℝ), Summable (fun k : ι => Real.exp (-(y k) * r)) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hs : 0 < r * t ^ β := mul_pos hr0 htβ
      have hbase : Summable (fun k : ι =>
          Real.exp (-(r * t ^ β) * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) :=
        (hZ_sum (r * t ^ β) hs).comp_injective Subtype.val_injective
      refine hbase.congr fun k => ?_
      dsimp [y]; congr 1; ring
    have hZ₁_eq : ∀ r ∈ Set.Ioi (0 : ℝ), Z₁ r = ∑' k : ι, Real.exp (-(y k) * r) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hs : 0 < r * t ^ β := mul_pos hr0 htβ
      dsimp [Z₁]
      rw [hZ_sub1 (r * t ^ β) hs]
      refine tsum_congr fun k => ?_
      dsimp [y]; congr 1; ring
    have hZ₁_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ Z₁ r := by
      intro r hr
      rw [hZ₁_eq r hr]
      exact tsum_nonneg fun k => (Real.exp_pos (-(y k) * r)).le
    let Z₁_meas : ℝ → ℝ := fun r =>
      (∑' k : ι, ENNReal.ofReal (Real.exp (-(y k) * r))).toReal
    have hZ₁_meas_meas : Measurable Z₁_meas :=
      ENNReal.measurable_toReal.comp (Measurable.tsum fun k =>
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
    have hZ₁_eq_meas : ∀ r ∈ Set.Ioi (0 : ℝ), Z₁ r = Z₁_meas r := by
      intro r hr
      dsimp [Z₁_meas]
      rw [hZ₁_eq r hr,
        ← ENNReal.ofReal_tsum_of_nonneg (fun k => (Real.exp_pos (-(y k) * r)).le) (hZ₁_sum r hr),
        ENNReal.toReal_ofReal (tsum_nonneg fun k => (Real.exp_pos (-(y k) * r)).le)]
    have hZ₁_aesm : AEStronglyMeasurable Z₁ (volume.restrict (Set.Ioi 0)) :=
      hZ₁_meas_meas.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => (hZ₁_eq_meas r hr).symm)
    -- Integrability of the majorant `r ↦ C_R * r^K * Z₁ r` via `lintegral_tsum`
    have hInt_dom : IntegrableOn (fun r : ℝ => C_R * r ^ K * Z₁ r) (Set.Ioi 0) volume := by
      have hnonneg_dom : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ C_R * r ^ K * Z₁ r :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
          have hr0 : 0 < r := hr
          exact mul_nonneg (mul_nonneg hCR_pos.le (pow_nonneg hr0.le K)) (hZ₁_nonneg r hr)
      refine ⟨((continuous_const.mul (continuous_pow K)).aestronglyMeasurable).mul hZ₁_aesm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnonneg_dom]
      have hrew_r : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (C_R * r ^ K * Z₁ r) =
          ∑' k : ι, ENNReal.ofReal C_R * ENNReal.ofReal (r ^ K * Real.exp (-(y k) * r)) := by
        intro r hr
        have hr0 : 0 < r := hr
        rw [hZ₁_eq r hr,
          ENNReal.ofReal_mul (mul_nonneg hCR_pos.le (pow_nonneg hr0.le K)),
          ENNReal.ofReal_tsum_of_nonneg (fun k => (Real.exp_pos (-(y k) * r)).le) (hZ₁_sum r hr),
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [ENNReal.ofReal_mul hCR_pos.le, mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg hr0.le K)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew_r, lintegral_tsum]
      · have hterm_eval : ∀ k : ι,
            ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal C_R * ENNReal.ofReal (r ^ K * Real.exp (-(y k) * r)) =
            ENNReal.ofReal ((C₁ * t ^ (-β * ((K : ℝ) + 1))) *
              ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ (-(α * ((K : ℝ) + 1)))) := by
          intro k
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            (integral_pow_mul_exp_neg_mul_Ioi_M9 K (y k) (hy_pos k)).2.1,
            ← ENNReal.ofReal_mul hCR_pos.le]
          congr 1
          have hk_pos : 0 < ‖(k : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr k.2
          have h2π : 0 < 2 * Real.pi := by positivity
          have hy_pow : (y k) ^ (-((K : ℝ) + 1)) =
              t ^ (-β * ((K : ℝ) + 1)) * (2 * Real.pi) ^ (-(α * ((K : ℝ) + 1))) *
                ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ (-(α * ((K : ℝ) + 1))) := by
            dsimp [y]
            rw [Real.mul_rpow htβ.le (Real.rpow_nonneg (mul_pos h2π hk_pos).le α),
              ← Real.rpow_mul ht.le, show β * -((K : ℝ) + 1) = -β * ((K : ℝ) + 1) by ring,
              Real.mul_rpow h2π.le hk_pos.le,
              Real.mul_rpow (Real.rpow_nonneg h2π.le α) (Real.rpow_nonneg hk_pos.le α),
              ← Real.rpow_mul h2π.le, ← Real.rpow_mul hk_pos.le,
              show α * -((K : ℝ) + 1) = -(α * ((K : ℝ) + 1)) by ring]
            ring
          rw [hy_pow]; dsimp [C₁]; ring
        simp_rw [hterm_eval]
        rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun k : ι => mul_nonneg (mul_nonneg hC₁_pos.le
                (Real.rpow_nonneg ht.le (-β * ((K : ℝ) + 1))))
                (Real.rpow_nonneg (norm_nonneg (k : EuclideanSpace ℝ (Fin d)))
                  (-(α * ((K : ℝ) + 1)))))
              (hsum_ζ.mul_left (C₁ * t ^ (-β * ((K : ℝ) + 1))))]
        exact ENNReal.ofReal_lt_top
      · intro k
        exact (measurable_const.mul (ENNReal.measurable_ofReal.comp
          ((continuous_pow K).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable)).aemeasurable
    have hInt_absR : IntegrableOn (fun r : ℝ => |mainardiWrightRemainder β K r| * Z₁ r)
        (Set.Ioi 0) volume := by
      refine hInt_dom.mono' (hR_cont.abs.aestronglyMeasurable.mul hZ₁_aesm)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
      have hr0 : 0 < r := hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hZ₁_nonneg r hr))]
      exact mul_le_mul_of_nonneg_right (hR_bound r hr0) (hZ₁_nonneg r hr)
    have hInt_R : IntegrableOn (fun r : ℝ => mainardiWrightRemainder β K r * Z₁ r)
        (Set.Ioi 0) volume := by
      refine hInt_dom.mono' (hR_cont.aestronglyMeasurable.mul hZ₁_aesm)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
      have hr0 : 0 < r := hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ₁_nonneg r hr)]
      exact mul_le_mul_of_nonneg_right (hR_bound r hr0) (hZ₁_nonneg r hr)
    -- Interchange `tsum` and `∫` via `exists_injective_nat` + Dominated Convergence
    have hEq_int : mittagLefflerSubtractedTrace Λ α β t =
        ∫ r in Set.Ioi 0, mainardiWrightRemainder β K r * Z₁ r ∂volume := by
      classical
      obtain ⟨e, he⟩ := exists_injective_nat ι
      let termN : ℕ → ℝ → ℝ := fun n r =>
        if h : ∃ k : ι, e k = n then
          mainardiWrightRemainder β K r * Real.exp (-(y h.choose) * r)
        else 0
      let valN : ℕ → ℝ := fun n =>
        if h : ∃ k : ι, e k = n then
          mittagLefflerSubtractedTerm β α t K ‖(h.choose : EuclideanSpace ℝ (Fin d))‖
        else 0
      have htermN_e : ∀ (k : ι) (r : ℝ),
          termN (e k) r = mainardiWrightRemainder β K r * Real.exp (-(y k) * r) := by
        intro k r
        have hex : ∃ k' : ι, e k' = e k := ⟨k, rfl⟩
        have hch : hex.choose = k := he hex.choose_spec
        dsimp [termN]
        rw [dif_pos hex, hch]
      have hvalN_e : ∀ k : ι,
          valN (e k) = mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖ := by
        intro k
        have hex : ∃ k' : ι, e k' = e k := ⟨k, rfl⟩
        have hch : hex.choose = k := he hex.choose_spec
        dsimp [valN]
        rw [dif_pos hex, hch]
      have htermN_int : ∀ n : ℕ,
          IntegrableOn (termN n) (Set.Ioi 0) volume ∧
          ∫ r in Set.Ioi (0 : ℝ), termN n r = valN n := by
        intro n
        by_cases h : ∃ k : ι, e k = n
        · have hfun : termN n = fun r =>
              mainardiWrightRemainder β K r * Real.exp (-(y h.choose) * r) := by
            funext r; dsimp [termN]; rw [dif_pos h]
          have hval : valN n =
              mittagLefflerSubtractedTerm β α t K ‖(h.choose : EuclideanSpace ℝ (Fin d))‖ := by
            dsimp [valN]; rw [dif_pos h]
          rw [hfun, hval]
          have h9B := mittagLeffler_subtracted_laplace_representation β hβ0 hβ1 K
            (y h.choose) (hy_pos h.choose)
          exact ⟨h9B.1, h9B.2.symm⟩
        · have hfun : termN n = fun _ => (0 : ℝ) := by
            funext r; dsimp [termN]; rw [dif_neg h]
          have hval : valN n = 0 := by dsimp [valN]; rw [dif_neg h]
          rw [hfun, hval]
          exact ⟨integrableOn_zero, integral_zero _ _⟩
      have htend_int : Tendsto (fun N : ℕ =>
          ∫ r in Set.Ioi (0 : ℝ), ∑ n ∈ Finset.range N, termN n r)
          atTop (nhds (∫ r in Set.Ioi (0 : ℝ), mainardiWrightRemainder β K r * Z₁ r)) := by
        refine tendsto_integral_of_dominated_convergence (fun r => C_R * r ^ K * Z₁ r)
          (fun N => (integrable_finsetSum (Finset.range N) fun n _ =>
            (htermN_int n).1).aestronglyMeasurable)
          hInt_dom
          (fun N => ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
        · have hr0 : 0 < r := hr
          let domN : ℕ → ℝ := fun n =>
            if h : ∃ k : ι, e k = n then C_R * r ^ K * Real.exp (-(y h.choose) * r) else 0
          have hdomN_nonneg : ∀ n : ℕ, 0 ≤ domN n := by
            intro n; dsimp [domN]
            split_ifs with h
            · exact mul_nonneg (mul_nonneg hCR_pos.le (pow_nonneg hr0.le K))
                (Real.exp_pos (-(y h.choose) * r)).le
            · exact le_rfl
          have hdomN_has : HasSum domN (C_R * r ^ K * Z₁ r) := by
            have hbase : HasSum (fun k : ι => C_R * r ^ K * Real.exp (-(y k) * r))
                (C_R * r ^ K * Z₁ r) := by
              rw [hZ₁_eq r hr]
              exact (hZ₁_sum r hr).hasSum.mul_left (C_R * r ^ K)
            have hcomp : (domN ∘ e) = fun k : ι => C_R * r ^ K * Real.exp (-(y k) * r) := by
              funext k
              have hex : ∃ k' : ι, e k' = e k := ⟨k, rfl⟩
              have hch : hex.choose = k := he hex.choose_spec
              change domN (e k) = _
              dsimp [domN]; rw [dif_pos hex, hch]
            rw [← hcomp] at hbase
            exact (he.hasSum_iff (by
              intro n hn
              dsimp [domN]
              rw [dif_neg (by simpa [Set.mem_range] using hn)])).mp hbase
          calc
            ‖∑ n ∈ Finset.range N, termN n r‖
                ≤ ∑ n ∈ Finset.range N, ‖termN n r‖ := norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.range N, domN n := by
                  refine Finset.sum_le_sum fun n _ => ?_
                  dsimp [termN, domN]
                  split_ifs with h
                  · rw [abs_mul, abs_of_pos (Real.exp_pos (-(y h.choose) * r))]
                    exact mul_le_mul_of_nonneg_right (hR_bound r hr0)
                      (Real.exp_pos (-(y h.choose) * r)).le
                  · simp
            _ ≤ ∑' n : ℕ, domN n :=
                  hdomN_has.summable.sum_le_tsum (Finset.range N) fun n _ => hdomN_nonneg n
            _ = C_R * r ^ K * Z₁ r := hdomN_has.tsum_eq
        · have hbase : HasSum (fun k : ι =>
              mainardiWrightRemainder β K r * Real.exp (-(y k) * r))
              (mainardiWrightRemainder β K r * Z₁ r) := by
            rw [hZ₁_eq r hr]
            exact (hZ₁_sum r hr).hasSum.mul_left (mainardiWrightRemainder β K r)
          have hcomp : ((fun n => termN n r) ∘ e) =
              fun k : ι => mainardiWrightRemainder β K r * Real.exp (-(y k) * r) := by
            funext k; exact htermN_e k r
          rw [← hcomp] at hbase
          have hhas := (he.hasSum_iff (by
            intro n hn
            dsimp [termN]
            rw [dif_neg (by simpa [Set.mem_range] using hn)])).mp hbase
          exact hhas.tendsto_sum_nat
      have hsum_raw : Summable (fun k : ι =>
          mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖) :=
        Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum_abs t ht)
      have hvalN_has : HasSum valN (mittagLefflerSubtractedTrace Λ α β t) := by
        have hbase : HasSum (fun k : ι =>
            mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖)
            (mittagLefflerSubtractedTrace Λ α β t) := hsum_raw.hasSum
        have hcomp : (valN ∘ e) = fun k : ι =>
            mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖ := by
          funext k; exact hvalN_e k
        rw [← hcomp] at hbase
        exact (he.hasSum_iff (by
          intro n hn
          dsimp [valN]
          rw [dif_neg (by simpa [Set.mem_range] using hn)])).mp hbase
      have htend_val : Tendsto (fun N : ℕ =>
          ∫ r in Set.Ioi (0 : ℝ), ∑ n ∈ Finset.range N, termN n r)
          atTop (nhds (mittagLefflerSubtractedTrace Λ α β t)) := by
        refine hvalN_has.tendsto_sum_nat.congr fun N => ?_
        rw [integral_finsetSum (Finset.range N) fun n _ => (htermN_int n).1]
        exact Finset.sum_congr rfl fun n _ => (htermN_int n).2.symm
      exact tendsto_nhds_unique htend_val htend_int
    exact ⟨hInt_absR, hInt_R, hEq_int⟩
  -- Conclusion 3b: Uniform scale-split bound for all `t > 0`, `r₀ > 0`
  have hsplit_bound : ∀ (t r₀ : ℝ), 0 < t → 0 < r₀ →
      |mittagLefflerSubtractedTrace Λ α β t| ≤
        C₂ * (r₀ ^ (K + 1 : ℕ) + t ^ (-β * ((d : ℝ) / α)) * r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α)) +
        ∫ r in Set.Ici r₀,
          |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume := by
    intro t r₀ ht hr₀
    obtain ⟨hInt_absR, hInt_R, hEq_int⟩ := hint_and_eq t ht
    have htβ : 0 < t ^ β := Real.rpow_pos_of_pos ht β
    have hZ₁_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ fractionalHeatTrace Λ α (r * t ^ β) - 1 := by
      intro r hr
      have hr0 : 0 < r := hr
      rw [hZ_sub1 (r * t ^ β) (mul_pos hr0 htβ)]
      exact tsum_nonneg fun k =>
        (Real.exp_pos (-(r * t ^ β) * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)).le
    have h1 : |mittagLefflerSubtractedTrace Λ α β t| ≤
        ∫ r in Set.Ioi (0 : ℝ),
          |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1) := by
      rw [hEq_int]
      have hnorm : |∫ r in Set.Ioi (0 : ℝ),
            mainardiWrightRemainder β K r * (fractionalHeatTrace Λ α (r * t ^ β) - 1)| ≤
          ∫ r in Set.Ioi (0 : ℝ),
            |mainardiWrightRemainder β K r * (fractionalHeatTrace Λ α (r * t ^ β) - 1)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun r : ℝ =>
            mainardiWrightRemainder β K r * (fractionalHeatTrace Λ α (r * t ^ β) - 1))
      refine le_trans hnorm (le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_))
      rw [abs_mul, abs_of_nonneg (hZ₁_nonneg r hr)]
    -- Split `(0, ∞) = (0, r₀) ∪ [r₀, ∞)`
    have hpart : Set.Ioo (0 : ℝ) r₀ ∪ Set.Ici r₀ = Set.Ioi 0 := by
      ext r
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
      constructor
      · rintro (⟨h0, _⟩ | hge)
        · exact h0
        · exact lt_of_lt_of_le hr₀ hge
      · intro h0
        rcases lt_or_ge r r₀ with hlt | hge
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr hge
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) r₀) (Set.Ici r₀) := by
      rw [Set.disjoint_left]
      intro r hr1 hr2
      exact not_lt_of_ge hr2 hr1.2
    have hInt_Ioo : IntegrableOn (fun r : ℝ =>
        |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1))
        (Set.Ioo 0 r₀) volume :=
      hInt_absR.mono_set Set.Ioo_subset_Ioi_self
    have hInt_Ici : IntegrableOn (fun r : ℝ =>
        |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1))
        (Set.Ici r₀) volume :=
      hInt_absR.mono_set (fun r hr => lt_of_lt_of_le hr₀ hr)
    rw [← hpart, setIntegral_union hdisj measurableSet_Ici hInt_Ioo hInt_Ici] at h1
    refine le_trans h1 (add_le_add ?_ le_rfl)
    -- Bound the small-`r` integral over `(0, r₀)` using 9A + 9C
    let p : ℝ := (K : ℝ) - (d : ℝ) / α
    have hp_gt : (-1 : ℝ) < p := by dsimp [p]; linarith
    have hp1 : p + 1 = (K : ℝ) + 1 - (d : ℝ) / α := by dsimp [p]; ring
    have hInt_pow1 : IntegrableOn (fun r : ℝ => (C_R * A_W) * r ^ K) (Set.Ioo 0 r₀) volume :=
      (((continuous_const.mul (continuous_pow K)).continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self)
    have hInt_pow2 : IntegrableOn (fun r : ℝ =>
        (C_R * B_W * t ^ (-β * ((d : ℝ) / α))) * r ^ p) (Set.Ioo 0 r₀) volume := by
      have hbase : IntegrableOn (fun r : ℝ => r ^ p) (Set.Ioo 0 r₀) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le).mp
          (intervalIntegral.intervalIntegrable_rpow' hp_gt)).mono_set Set.Ioo_subset_Ioc_self
      exact hbase.const_mul (C_R * B_W * t ^ (-β * ((d : ℝ) / α)))
    have hpt : ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1) ≤
        (C_R * A_W) * r ^ K + (C_R * B_W * t ^ (-β * ((d : ℝ) / α))) * r ^ p := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hs : 0 < r * t ^ β := mul_pos hr0 htβ
      have hR_le := hR_bound r hr0
      have hZ_le := hZ_bound (r * t ^ β) hs
      have hprod := mul_le_mul hR_le hZ_le (hZ₁_nonneg r hr0)
        (mul_nonneg hCR_pos.le (pow_nonneg hr0.le K))
      have hpow_s : (r * t ^ β) ^ (-((d : ℝ) / α)) =
          t ^ (-β * ((d : ℝ) / α)) * r ^ (-((d : ℝ) / α)) := by
        rw [Real.mul_rpow hr0.le htβ.le, ← Real.rpow_mul ht.le,
          show β * -((d : ℝ) / α) = -β * ((d : ℝ) / α) by ring, mul_comm]
      have hpow_r : r ^ K * r ^ (-((d : ℝ) / α)) = r ^ p := by
        rw [← Real.rpow_natCast r K, ← Real.rpow_add hr0,
          show (K : ℝ) + -((d : ℝ) / α) = p by dsimp [p]; ring]
      calc
        |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1)
            ≤ C_R * r ^ K * (A_W + B_W * (r * t ^ β) ^ (-((d : ℝ) / α))) := hprod
        _ = (C_R * A_W) * r ^ K +
              (C_R * B_W * t ^ (-β * ((d : ℝ) / α))) * (r ^ K * r ^ (-((d : ℝ) / α))) := by
              rw [hpow_s]; ring
        _ = (C_R * A_W) * r ^ K + (C_R * B_W * t ^ (-β * ((d : ℝ) / α))) * r ^ p := by
              rw [hpow_r]
    have hmono := integral_mono_ae hInt_Ioo (hInt_pow1.add hInt_pow2)
      (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
    change ∫ r in Set.Ioo (0 : ℝ) r₀,
        |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1) ≤
      ∫ r in Set.Ioo (0 : ℝ) r₀,
        ((C_R * A_W) * r ^ K + (C_R * B_W * t ^ (-β * ((d : ℝ) / α))) * r ^ p) at hmono
    rw [integral_add hInt_pow1 hInt_pow2, integral_const_mul, integral_const_mul] at hmono
    have hval1 : ∫ r in Set.Ioo (0 : ℝ) r₀, r ^ K = r₀ ^ (K + 1 : ℕ) / ((K : ℝ) + 1) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₀.le,
        integral_pow, zero_pow (Nat.succ_ne_zero K), sub_zero]
    have hval2 : ∫ r in Set.Ioo (0 : ℝ) r₀, r ^ p =
        r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α) / ((K : ℝ) + 1 - (d : ℝ) / α) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₀.le,
        integral_rpow (Or.inl hp_gt), hp1, Real.zero_rpow hexp_pos.ne', sub_zero]
    rw [hval1, hval2] at hmono
    refine le_trans hmono ?_
    have hC₂_1 : C_R * A_W / ((K : ℝ) + 1) ≤ C₂ := le_max_left _ _
    have hC₂_2 : C_R * B_W / ((K : ℝ) + 1 - (d : ℝ) / α) ≤ C₂ := le_max_right _ _
    have hterm1 : C_R * A_W * (r₀ ^ (K + 1 : ℕ) / ((K : ℝ) + 1)) ≤ C₂ * r₀ ^ (K + 1 : ℕ) := by
      rw [show C_R * A_W * (r₀ ^ (K + 1 : ℕ) / ((K : ℝ) + 1)) =
          (C_R * A_W / ((K : ℝ) + 1)) * r₀ ^ (K + 1 : ℕ) by ring]
      exact mul_le_mul_of_nonneg_right hC₂_1 (pow_nonneg hr₀.le (K + 1))
    have hterm2 : C_R * B_W * t ^ (-β * ((d : ℝ) / α)) *
          (r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α) / ((K : ℝ) + 1 - (d : ℝ) / α)) ≤
        C₂ * (t ^ (-β * ((d : ℝ) / α)) * r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α)) := by
      rw [show C_R * B_W * t ^ (-β * ((d : ℝ) / α)) *
            (r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α) / ((K : ℝ) + 1 - (d : ℝ) / α)) =
          (C_R * B_W / ((K : ℝ) + 1 - (d : ℝ) / α)) *
            (t ^ (-β * ((d : ℝ) / α)) * r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α)) by ring]
      exact mul_le_mul_of_nonneg_right hC₂_2
        (mul_nonneg (Real.rpow_nonneg ht.le (-β * ((d : ℝ) / α)))
          (Real.rpow_nonneg hr₀.le ((K : ℝ) + 1 - (d : ℝ) / α)))
    linarith
  exact ⟨hsum_abs, fun t ht => ⟨(hint_and_eq t ht).2.1, (hint_and_eq t ht).2.2⟩,
    ⟨C₁, C₂, hC₁_pos, hC₂_pos, htrace_bound, hsplit_bound⟩⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α β : ℝ) (hα0 : 0 < α) (hα2 : α ≤ 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let K := Nat.floor ((d : ℝ) / α)
    (∀ t : ℝ, 0 < t →
      Summable (fun k : { k : FractionalTorusHeatTrace.dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
        |FractionalTorusHeatTrace.mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖|)) ∧
    (∀ t : ℝ, 0 < t →
      IntegrableOn (fun r : ℝ =>
        FractionalTorusHeatTrace.mainardiWrightRemainder β K r * (FractionalTorusHeatTrace.fractionalHeatTrace Λ α (r * t ^ β) - 1))
        (Set.Ioi 0) volume ∧
      FractionalTorusHeatTrace.mittagLefflerSubtractedTrace Λ α β t =
        ∫ r in Set.Ioi 0,
          FractionalTorusHeatTrace.mainardiWrightRemainder β K r * (FractionalTorusHeatTrace.fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ t : ℝ, 0 < t →
        ∑' k : { k : FractionalTorusHeatTrace.dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
          |FractionalTorusHeatTrace.mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖| ≤
          C₁ * t ^ (-β * ((K : ℝ) + 1)) * FractionalTorusHeatTrace.epsteinZeta (FractionalTorusHeatTrace.dualLattice Λ) (α * ((K : ℝ) + 1))) ∧
      (∀ (t r₀ : ℝ), 0 < t → 0 < r₀ →
        |FractionalTorusHeatTrace.mittagLefflerSubtractedTrace Λ α β t| ≤
          C₂ * (r₀ ^ (K + 1 : ℕ) + t ^ (-β * ((d : ℝ) / α)) * r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α)) +
          ∫ r in Set.Ici r₀,
            |FractionalTorusHeatTrace.mainardiWrightRemainder β K r| * (FractionalTorusHeatTrace.fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume)) := by
  exact FractionalTorusHeatTrace.time_fractional_mittag_leffler_scale_split_proof d hd Λ α β hα0 hα2 hβ0 hβ1