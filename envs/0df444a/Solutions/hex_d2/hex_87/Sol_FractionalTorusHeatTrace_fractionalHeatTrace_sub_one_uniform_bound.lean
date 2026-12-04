-- Prove2me | solution 1 for FractionalTorusHeatTrace.fractionalHeatTrace_sub_one_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T16:02:35.868223+00:00
-- url     : https://prove2.me/submissions/03a0cfab-5137-4f9b-9d17-7e3e6fb0f9db

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Theorems.hex_92.hex_52.Thm_FractionalTorusHeatTrace_dualLattice_isZLattice_and_lmin_pos
import Theorems.hex_9b.hex_6d.Thm_FractionalTorusHeatTrace_summable_exp_neg_mul_norm_rpow_lattice
import Theorems.hex_45.hex_60.Thm_FractionalTorusHeatTrace_classicalThetaTrace_poisson_identity
import Theorems.hex_1a.hex_a8.Thm_FractionalTorusHeatTrace_exists_unique_stableSubordinatorMeasure
import Theorems.hex_de.hex_b3.Thm_FractionalTorusHeatTrace_fractionalHeatTrace_subordination
import Theorems.hex_bd.hex_bd.Thm_FractionalTorusHeatTrace_scale_split_dual_trace_identity
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem fractionalHeatTrace_sub_one_uniform_bound_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    (∀ s : ℝ, 0 < s →
      Summable (fun k : dualLattice Λ =>
        Real.exp (-s * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α))) ∧
    (∀ s : ℝ, 0 < s →
      fractionalHeatTrace Λ α s - 1 =
        ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
          Real.exp (-s * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) ∧
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ s : ℝ, 0 < s →
      fractionalHeatTrace Λ α s - 1 ≤ A + B * s ^ (-((d : ℝ) / α))) := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  obtain ⟨hdiscDual, hlatDual, _, _, _, _, _⟩ := dualLattice_isZLattice_and_lmin_pos d hd Λ
  have : DiscreteTopology (dualLattice Λ) := hdiscDual
  have : IsZLattice ℝ (dualLattice Λ) := hlatDual
  -- 1. Unconditional summability for all `s > 0`
  have hsum : ∀ s : ℝ, 0 < s →
      Summable (fun k : dualLattice Λ =>
        Real.exp (-s * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) := by
    intro s hs
    have hc : 0 < s * (2 * Real.pi) ^ α :=
      mul_pos hs (Real.rpow_pos_of_pos (by positivity) α)
    have hbase := summable_exp_neg_mul_norm_rpow_lattice d hd (dualLattice Λ) α
      (s * (2 * Real.pi) ^ α) hα0 hc
    refine hbase.congr fun k => ?_
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (norm_nonneg (k : EuclideanSpace ℝ (Fin d)))]
    congr 1
    ring
  -- 2. Excited-mode expansion `Z_{Λ,α}(s) - 1 = ∑_{k ∈ Λ* \ {0}} ...`
  have hsub1 : ∀ s : ℝ, 0 < s →
      fractionalHeatTrace Λ α s - 1 =
        ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
          Real.exp (-s * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α) := by
    classical
    intro s hs
    let f : dualLattice Λ → ℝ := fun k =>
      Real.exp (-s * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)
    let f₀ : dualLattice Λ → ℝ := fun k => if k = 0 then f 0 else 0
    let f₁ : dualLattice Λ → ℝ := fun k => if k = 0 then 0 else f k
    have hf0_val : f 0 = 1 := by
      dsimp [f]
      simp [Real.zero_rpow hα0.ne']
    have hf_split : (fun k : dualLattice Λ => f₀ k + f₁ k) = f := by
      funext k
      by_cases hk : k = 0 <;> simp [f₀, f₁, hk]
    have hg_sum : Summable (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } => f k.1) :=
      (hsum s hs).comp_injective Subtype.val_injective
    have hf₁_has : HasSum f₁
        (∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 }, f k.1) := by
      have hcomp : (f₁ ∘ Subtype.val) =
          fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } => f k.1 := by
        funext k
        change f₁ k.1 = f k.1
        have hne : k.1 ≠ 0 := by
          intro h0
          apply k.2
          simp [h0]
        simp [f₁, hne]
      have hvanish : ∀ k : dualLattice Λ,
          k ∉ Set.range (Subtype.val : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } → dualLattice Λ) →
          f₁ k = 0 := by
        intro k hk
        by_cases h0 : k = 0
        · simp [f₁, h0]
        · exfalso
          apply hk
          have hv : (k : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h => h0 (Subtype.ext h)
          exact ⟨⟨k, hv⟩, rfl⟩
      refine (Subtype.val_injective.hasSum_iff hvanish).mp ?_
      rw [hcomp]
      exact hg_sum.hasSum
    have htotal : HasSum f (1 + ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 }, f k.1) := by
      have hsum_add : HasSum (fun k : dualLattice Λ => f₀ k + f₁ k)
          (f 0 + ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 }, f k.1) :=
        (hasSum_ite_eq (0 : dualLattice Λ) (f 0)).add hf₁_has
      rwa [hf_split, hf0_val] at hsum_add
    have htsum : fractionalHeatTrace Λ α s =
        1 + ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 }, f k.1 :=
      htotal.tsum_eq
    linarith
  -- Shared monotonicity helpers for `classicalThetaTrace` and `dualSpatialNonzeroSum`
  have hcov_nonneg : 0 ≤ torusCovolume Λ := by
    have hp1 := classicalThetaTrace_poisson_identity d hd Λ 1 one_pos
    have hth0 : 0 ≤ classicalThetaTrace Λ 1 :=
      tsum_nonneg fun k => (Real.exp_pos (-4 * Real.pi ^ 2 * 1 *
        ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)).le
    have hfac1 : 0 < (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) (-(d : ℝ) / 2)
    have hfac2 : 0 < 1 + dualSpatialNonzeroSum Λ 1 := by
      have hsp0 : 0 ≤ dualSpatialNonzeroSum Λ 1 :=
        tsum_nonneg fun n => (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * 1))).le
      linarith
    have heq : classicalThetaTrace Λ 1 =
        torusCovolume Λ * ((4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (1 + dualSpatialNonzeroSum Λ 1)) := by
      rw [hp1.2.2.2]; ring
    nlinarith [mul_pos hfac1 hfac2]
  have hspatial_mono : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      dualSpatialNonzeroSum Λ τ ≤ dualSpatialNonzeroSum Λ 1 := by
    intro τ hτ hτ1
    have hsumτ := (classicalThetaTrace_poisson_identity d hd Λ τ hτ).2.1
    have hsum1 := (classicalThetaTrace_poisson_identity d hd Λ 1 one_pos).2.1
    refine hasSum_le (fun n => ?_) hsumτ.hasSum hsum1.hasSum
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div]
    refine neg_le_neg ?_
    exact div_le_div_of_nonneg_left (sq_nonneg ‖(n : EuclideanSpace ℝ (Fin d))‖)
      (by positivity : 0 < 4 * τ) (by linarith)
  have htheta_mono : ∀ τ : ℝ, 1 ≤ τ →
      classicalThetaTrace Λ τ ≤ classicalThetaTrace Λ 1 := by
    intro τ hτ1
    have hsumτ := (classicalThetaTrace_poisson_identity d hd Λ τ (lt_of_lt_of_le zero_lt_one hτ1)).1
    have hsum1 := (classicalThetaTrace_poisson_identity d hd Λ 1 one_pos).1
    refine hasSum_le (fun k => ?_) hsumτ.hasSum hsum1.hasSum
    refine Real.exp_le_exp.mpr ?_
    have hcoeff : 0 ≤ 4 * Real.pi ^ 2 * ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by positivity
    nlinarith
  have hsp1_nonneg : 0 ≤ dualSpatialNonzeroSum Λ 1 :=
    tsum_nonneg fun n => (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * 1))).le
  have hth1_nonneg : 0 ≤ classicalThetaTrace Λ 1 :=
    tsum_nonneg fun k => (Real.exp_pos (-4 * Real.pi ^ 2 * 1 *
      ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)).le
  -- 3. Uniform Weyl envelope across `0 < α ≤ 2`
  have hbound : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ s : ℝ, 0 < s →
      fractionalHeatTrace Λ α s - 1 ≤ A + B * s ^ (-((d : ℝ) / α)) := by
    rcases hα2.eq_or_lt with rfl | hα2_lt
    · -- Endpoint `α = 2`: `fractionalHeatTrace Λ 2 s = classicalThetaTrace Λ s`
      have hZ_eq_theta : ∀ s : ℝ, fractionalHeatTrace Λ 2 s = classicalThetaTrace Λ s := by
        intro s
        refine tsum_congr fun k => ?_
        rw [Real.rpow_two]
        congr 1
        ring
      let A : ℝ := classicalThetaTrace Λ 1 + 1
      let B : ℝ := torusCovolume Λ * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        (1 + dualSpatialNonzeroSum Λ 1) + 1
      have hA_pos : 0 < A := by dsimp [A]; linarith
      have hB_pos : 0 < B := by
        dsimp [B]
        have h4π : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) :=
          Real.rpow_nonneg (by positivity) (-(d : ℝ) / 2)
        nlinarith [mul_nonneg hcov_nonneg h4π]
      refine ⟨A, B, hA_pos, hB_pos, fun s hs => ?_⟩
      rw [hZ_eq_theta s]
      have hs_pow_pos : 0 < s ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos hs (-((d : ℝ) / 2))
      by_cases hs1 : 1 ≤ s
      · have hle := htheta_mono s hs1
        dsimp [A]
        nlinarith [mul_pos hB_pos hs_pow_pos]
      · push Not at hs1
        have hp := (classicalThetaTrace_poisson_identity d hd Λ s hs).2.2.2
        have hsp := hspatial_mono s hs hs1.le
        have hsplit_pow : (4 * Real.pi * s) ^ (-(d : ℝ) / 2) =
            (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-((d : ℝ) / 2)) := by
          rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) hs.le, neg_div]
        have hstep : classicalThetaTrace Λ s ≤
            (torusCovolume Λ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + dualSpatialNonzeroSum Λ 1)) *
              s ^ (-((d : ℝ) / 2)) := by
          rw [hp, hsplit_pow]
          have hpre : 0 ≤ torusCovolume Λ * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-((d : ℝ) / 2))) :=
            mul_nonneg hcov_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) (-(d : ℝ) / 2))
              hs_pow_pos.le)
          have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + dualSpatialNonzeroSum Λ s ≤
            1 + dualSpatialNonzeroSum Λ 1) hpre
          linarith
        dsimp [B] at hB_pos ⊢
        nlinarith [hA_pos, hs_pow_pos]
    · -- Subordinator regime `0 < α < 2` via `scale_split_dual_trace_identity` at `u₀ = s^(-2/α)`
      obtain ⟨μ, hμ, _⟩ := exists_unique_stableSubordinatorMeasure α hα0 hα2_lt
      have : IsProbabilityMeasure μ := hμ.isProb
      have hweyl_nonneg : 0 ≤ weylConstant d Λ α := by
        unfold weylConstant
        have hΓ1 : 0 < Real.Gamma ((d : ℝ) / α) := Real.Gamma_pos_of_pos (div_pos hd_pos hα0)
        have hΓ2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hd_pos)
        have h4π : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) :=
          Real.rpow_pos_of_pos (by positivity) ((d : ℝ) / 2)
        exact mul_nonneg hcov_nonneg (div_nonneg (by positivity) (by positivity))
      let A : ℝ := classicalThetaTrace Λ 1 + 1
      let B : ℝ := (1 + dualSpatialNonzeroSum Λ 1) * weylConstant d Λ α + 1
      have hA_pos : 0 < A := by dsimp [A]; linarith
      have hB_pos : 0 < B := by dsimp [B]; nlinarith
      refine ⟨A, B, hA_pos, hB_pos, fun s hs => ?_⟩
      let u₀ : ℝ := s ^ (-(2 : ℝ) / α)
      have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos hs (-(2 : ℝ) / α)
      have hspow_pos : 0 < s ^ ((2 : ℝ) / α) := Real.rpow_pos_of_pos hs ((2 : ℝ) / α)
      have hcancel : s ^ ((2 : ℝ) / α) * u₀ = 1 := by
        dsimp [u₀]
        rw [← Real.rpow_add hs, show (2 : ℝ) / α + -(2 : ℝ) / α = 0 by ring, Real.rpow_zero]
      obtain ⟨_, hInt_theta_Ioi, _⟩ :=
        fractionalHeatTrace_subordination d hd Λ α hα0 hα2_lt μ hμ s hs
      obtain ⟨hInt_Ioo, hInt_Ici, hweyl_int, hsplit⟩ :=
        scale_split_dual_trace_identity d hd Λ α hα0 hα2_lt μ hμ s hs u₀ hu₀_pos
      let W : ℝ → ℝ := fun u =>
        torusCovolume Λ * (4 * Real.pi * s ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2)
      have hW_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u := by
        intro u hu
        have hu0 : 0 < u := hu
        dsimp [W]
        exact mul_nonneg hcov_nonneg (Real.rpow_nonneg (by positivity) (-(d : ℝ) / 2))
      have hInt_W_Ioi : IntegrableOn W (Set.Ioi 0) μ := by
        refine hInt_theta_Ioi.mono'
          ((measurable_const.mul
            ((measurable_const.mul measurable_id).pow_const (-(d : ℝ) / 2))).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
        have hu0 : 0 < u := hu
        have hsu : 0 < s ^ ((2 : ℝ) / α) * u := mul_pos hspow_pos hu0
        have hp := (classicalThetaTrace_poisson_identity d hd Λ (s ^ ((2 : ℝ) / α) * u) hsu).2.2.2
        have hsp_nonneg : 0 ≤ dualSpatialNonzeroSum Λ (s ^ ((2 : ℝ) / α) * u) :=
          tsum_nonneg fun n => (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
            (4 * (s ^ ((2 : ℝ) / α) * u)))).le
        have hth_eq : classicalThetaTrace Λ (s ^ ((2 : ℝ) / α) * u) =
            W u * (1 + dualSpatialNonzeroSum Λ (s ^ ((2 : ℝ) / α) * u)) := by
          dsimp [W]; simpa [mul_assoc] using hp
        have hW0 := hW_nonneg u hu
        rw [Real.norm_eq_abs, abs_of_nonneg hW0, hth_eq]
        nlinarith
      -- Bound `(0, u₀)` integral by `(1 + dualSpatialNonzeroSum Λ 1) * weylLeadingTerm d Λ α s`
      have hIoo_bound :
          ∫ u in Set.Ioo 0 u₀,
            torusCovolume Λ * (4 * Real.pi * s ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
              (1 + dualSpatialNonzeroSum Λ (s ^ ((2 : ℝ) / α) * u)) ∂μ ≤
          (1 + dualSpatialNonzeroSum Λ 1) * weylLeadingTerm d Λ α s := by
        have hInt_W_Ioo : IntegrableOn W (Set.Ioo 0 u₀) μ :=
          hInt_W_Ioi.mono_set Set.Ioo_subset_Ioi_self
        have h1 : ∫ u in Set.Ioo 0 u₀,
              W u * (1 + dualSpatialNonzeroSum Λ (s ^ ((2 : ℝ) / α) * u)) ∂μ ≤
            ∫ u in Set.Ioo 0 u₀, (1 + dualSpatialNonzeroSum Λ 1) * W u ∂μ := by
          refine integral_mono_ae hInt_Ioo (hInt_W_Ioo.const_mul (1 + dualSpatialNonzeroSum Λ 1))
            (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
          have hu0 : 0 < u := hu.1
          have hsu_pos : 0 < s ^ ((2 : ℝ) / α) * u := mul_pos hspow_pos hu0
          have hsu_le1 : s ^ ((2 : ℝ) / α) * u ≤ 1 := by
            rw [← hcancel]
            exact mul_le_mul_of_nonneg_left hu.2.le hspow_pos.le
          have hsp := hspatial_mono (s ^ ((2 : ℝ) / α) * u) hsu_pos hsu_le1
          have hW0 := hW_nonneg u hu0
          nlinarith
        have h2 : ∫ u in Set.Ioo 0 u₀, W u ∂μ ≤ weylLeadingTerm d Λ α s := by
          rw [← hweyl_int]
          exact setIntegral_mono_set hInt_W_Ioi
            (ae_restrict_of_forall_mem measurableSet_Ioi hW_nonneg)
            (ae_of_all μ fun u (hu : u ∈ Set.Ioo 0 u₀) => hu.1)
        rw [integral_const_mul] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
      -- Bound `[u₀, ∞)` integral by `classicalThetaTrace Λ 1`
      have hIci_bound :
          ∫ u in Set.Ici u₀, classicalThetaTrace Λ (s ^ ((2 : ℝ) / α) * u) ∂μ ≤
          classicalThetaTrace Λ 1 := by
        have h1 : ∫ u in Set.Ici u₀, classicalThetaTrace Λ (s ^ ((2 : ℝ) / α) * u) ∂μ ≤
            (μ (Set.Ici u₀)).toReal * classicalThetaTrace Λ 1 := by
          have h := integral_mono_ae hInt_Ici (integrable_const (classicalThetaTrace Λ 1))
            (ae_restrict_of_forall_mem measurableSet_Ici fun u hu => ?_)
          · simpa only [setIntegral_const, smul_eq_mul, Measure.real] using h
          · have hsu_ge1 : 1 ≤ s ^ ((2 : ℝ) / α) * u := by
              rw [← hcancel]
              exact mul_le_mul_of_nonneg_left hu hspow_pos.le
            exact htheta_mono (s ^ ((2 : ℝ) / α) * u) hsu_ge1
        have hmu1 : (μ (Set.Ici u₀)).toReal ≤ 1 := by
          calc
            (μ (Set.Ici u₀)).toReal ≤ (μ Set.univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top μ Set.univ)
                (measure_mono (Set.subset_univ (Set.Ici u₀)))
            _ = 1 := by simp
        exact le_trans h1 (by nlinarith)
      have hs_pow_pos : 0 < s ^ (-((d : ℝ) / α)) := Real.rpow_pos_of_pos hs (-((d : ℝ) / α))
      unfold weylLeadingTerm at hIoo_bound
      dsimp [A, B]
      linarith
  exact ⟨hsum, hsub1, hbound⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    (∀ s : ℝ, 0 < s →
      Summable (fun k : FractionalTorusHeatTrace.dualLattice Λ =>
        Real.exp (-s * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α))) ∧
    (∀ s : ℝ, 0 < s →
      FractionalTorusHeatTrace.fractionalHeatTrace Λ α s - 1 =
        ∑' k : { k : FractionalTorusHeatTrace.dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
          Real.exp (-s * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) ∧
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ s : ℝ, 0 < s →
      FractionalTorusHeatTrace.fractionalHeatTrace Λ α s - 1 ≤ A + B * s ^ (-((d : ℝ) / α))) := by
  exact FractionalTorusHeatTrace.fractionalHeatTrace_sub_one_uniform_bound_proof d hd Λ α hα0 hα2