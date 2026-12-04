-- Prove2me | solution 1 for FractionalTorusHeatTrace.fractionalHeatTrace_subordination
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-02T15:58:11.508888+00:00
-- url     : https://prove2.me/submissions/1adebf45-ec4b-444b-b156-2c096a15b39e

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_92.hex_52.Thm_FractionalTorusHeatTrace_dualLattice_isZLattice_and_lmin_pos
import Theorems.hex_9b.hex_6d.Thm_FractionalTorusHeatTrace_summable_exp_neg_mul_norm_rpow_lattice

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

/-- Any full-rank `ℤ`-lattice in `ℝ^d` is countable. -/
private lemma countable_of_isZLattice {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] : Countable L := by
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  exact (Module.Free.chooseBasis ℤ L).equivFun.toEquiv.countable_iff.mpr inferInstance

theorem fractionalHeatTrace_subordination_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun k : dualLattice Λ =>
      Real.exp (-t * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) ∧
    IntegrableOn (fun u : ℝ => classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u))
      (Set.Ioi 0) μ ∧
    fractionalHeatTrace Λ α t =
      ∫ u in Set.Ioi 0, classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ := by
  obtain ⟨hdisc, hlat, _, _, _, _, _⟩ := dualLattice_isZLattice_and_lmin_pos d hd Λ
  have : DiscreteTopology (dualLattice Λ) := hdisc
  have : IsZLattice ℝ (dualLattice Λ) := hlat
  have : Countable (dualLattice Λ) := countable_of_isZLattice (dualLattice Λ)
  have : IsProbabilityMeasure μ := hμ.isProb
  -- 1. Summability of the fractional heat trace Z_{Λ,α}(t)
  have hsumZ : Summable (fun k : dualLattice Λ =>
      Real.exp (-t * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) := by
    have hbase := summable_exp_neg_mul_norm_rpow_lattice d hd (dualLattice Λ)
      α (t * (2 * Real.pi) ^ α) hα0 (by positivity)
    convert hbase using 1
    ext k
    rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
    congr 1; ring
  -- Define termwise classical heat-kernel summands f k u
  let f : dualLattice Λ → ℝ → ℝ := fun k u =>
    Real.exp (-4 * Real.pi ^ 2 * (t ^ ((2 : ℝ) / α) * u) *
      ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)
  have hf_meas : ∀ k : dualLattice Λ, Measurable (f k) := by
    intro k
    exact Real.continuous_exp.measurable.comp
      (((measurable_const.mul (measurable_const.mul measurable_id))).mul measurable_const)
  have hf_pos : ∀ k u, 0 < f k u := fun _ _ => Real.exp_pos _
  -- Because μ((-∞, 0]) = 0, restricting μ to (0, ∞) leaves μ unchanged
  have hae_pos : ∀ᵐ u ∂μ, u ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_iff]
    simpa [Set.Ioi, Set.Iic, not_lt] using hμ.supported_pos
  have hμ_restrict : μ.restrict (Set.Ioi 0) = μ :=
    Measure.restrict_eq_self_of_ae_mem hae_pos
  -- Termwise Laplace integral on (0, ∞) in ℝ≥0∞
  have hterm_lint : ∀ k : dualLattice Λ,
      ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (f k u) ∂μ =
      ENNReal.ofReal (Real.exp (-t * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) := by
    intro k
    let r : ℝ := ‖(k : EuclideanSpace ℝ (Fin d))‖
    let lam : ℝ := 4 * Real.pi ^ 2 * t ^ ((2 : ℝ) / α) * r ^ 2
    have hlam0 : 0 ≤ lam := by positivity
    have hfk_eq : ∀ u : ℝ, f k u = Real.exp (-lam * u) := by
      intro u; dsimp [f, lam, r]; congr 1; ring
    have hfk_int : IntegrableOn (f k) (Set.Ioi 0) μ := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp
          (((continuous_const.mul (continuous_const.mul continuous_id))).mul
            continuous_const)).aestronglyMeasurable
        1 (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [hfk_eq u, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hu0 : 0 < u := hu
      exact Real.exp_le_one_iff.mpr (by nlinarith [hu0.le])
    have hpow_eq : lam ^ (α / 2) = t * (2 * Real.pi * r) ^ α := by
      have hlam_fac : lam = t ^ ((2 : ℝ) / α) * (2 * Real.pi * r) ^ (2 : ℝ) := by
        dsimp [lam]; rw [Real.rpow_two]; ring
      rw [hlam_fac, Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul ht.le, ← Real.rpow_mul (by positivity)]
      have h1 : (2 : ℝ) / α * (α / 2) = 1 := by field_simp [hα0.ne']
      have h2 : (2 : ℝ) * (α / 2) = α := by ring
      rw [h1, h2, Real.rpow_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hfk_int (ae_of_all _ fun u => (hf_pos k u).le),
      hμ_restrict]
    simp_rw [hfk_eq]
    rw [hμ.laplace lam hlam0, hpow_eq, neg_mul]
  -- Pointwise Gaussian summability on (0, ∞) via 4A at α = 2
  have hsum_u : ∀ u ∈ Set.Ioi (0 : ℝ), Summable (fun k : dualLattice Λ => f k u) := by
    intro u hu
    have hcpos : 0 < 4 * Real.pi ^ 2 * (t ^ ((2 : ℝ) / α) * u) := by
      have hu0 : 0 < u := hu
      positivity
    have hbase := summable_exp_neg_mul_norm_rpow_lattice d hd (dualLattice Λ) 2
      (4 * Real.pi ^ 2 * (t ^ ((2 : ℝ) / α) * u)) (by norm_num) hcpos
    convert hbase using 1
    ext k
    dsimp [f]
    rw [Real.rpow_two]
    congr 1; ring
  -- Pointwise ENNReal identity on (0, ∞)
  have htheta_ofReal : ∀ u ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u)) =
      ∑' k : dualLattice Λ, ENNReal.ofReal (f k u) := by
    intro u hu
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => (hf_pos k u).le) (hsum_u u hu)
  -- Tonelli swap in ℝ≥0∞
  have hlint_eq :
      ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u)) ∂μ =
      ENNReal.ofReal (fractionalHeatTrace Λ α t) := by
    have hmeas_ofReal : ∀ k : dualLattice Λ,
        AEMeasurable (fun u => ENNReal.ofReal (f k u)) (μ.restrict (Set.Ioi 0)) :=
      fun k => (ENNReal.measurable_ofReal.comp (hf_meas k)).aemeasurable
    rw [setLIntegral_congr_fun measurableSet_Ioi htheta_ofReal,
      lintegral_tsum hmeas_ofReal]
    simp_rw [hterm_lint]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsumZ).symm
  -- 2. IntegrableOn via measurability of the ENNReal tsum + finite lintegral
  have htheta_nonneg : ∀ u : ℝ, 0 ≤ classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) :=
    fun _ => tsum_nonneg fun _ => (Real.exp_pos _).le
  have hInt : IntegrableOn (fun u : ℝ => classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u))
      (Set.Ioi 0) μ := by
    refine ⟨?_, ?_⟩
    · let g : ℝ → ℝ := fun u => (∑' k : dualLattice Λ, ENNReal.ofReal (f k u)).toReal
      have hg_meas : Measurable g :=
        ENNReal.measurable_toReal.comp
          (Measurable.tsum fun k => ENNReal.measurable_ofReal.comp (hf_meas k))
      refine hg_meas.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      dsimp [g]
      rw [← htheta_ofReal u hu, ENNReal.toReal_ofReal (htheta_nonneg u)]
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ htheta_nonneg), hlint_eq]
      exact ENNReal.ofReal_lt_top
  -- 3. Bochner integral equality
  have heq : fractionalHeatTrace Λ α t =
      ∫ u in Set.Ioi 0, classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ := by
    have hofReal := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ htheta_nonneg)
    rw [hlint_eq] at hofReal
    exact ((ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg htheta_nonneg)
      (tsum_nonneg fun _ => (Real.exp_pos _).le)).mp hofReal).symm
  exact ⟨hsumZ, hInt, heq⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : FractionalTorusHeatTrace.IsStableSubordinatorMeasure α μ)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun k : FractionalTorusHeatTrace.dualLattice Λ =>
      Real.exp (-t * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) ∧
    IntegrableOn (fun u : ℝ => FractionalTorusHeatTrace.classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u))
      (Set.Ioi 0) μ ∧
    FractionalTorusHeatTrace.fractionalHeatTrace Λ α t =
      ∫ u in Set.Ioi 0, FractionalTorusHeatTrace.classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ := by
  exact FractionalTorusHeatTrace.fractionalHeatTrace_subordination_proof d hd Λ α hα0 hα2 μ hμ t ht
