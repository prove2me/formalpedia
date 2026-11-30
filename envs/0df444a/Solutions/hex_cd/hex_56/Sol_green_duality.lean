-- Prove2me | solution 1 for green_duality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:50.740644+00:00
-- url     : https://prove2.me/submissions/ba9e6ff6-4650-424f-a451-ca52eeed38ea

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_7e.hex_a3.Thm_diskGreen_symm
public import Theorems.hex_d0.hex_06.Thm_integral_abs_diskGreen_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
theorem _root_.solution {f χ : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball 0 1)))
    (hfm : StronglyMeasurable f) (hχ : Continuous χ) (hχs : ∀ x ∉ ball (0 : ℂ) 1, χ x = 0)
    {Mχ : ℝ} (hχb : ∀ x, |χ x| ≤ Mχ) :
    ∫ η in ball (0 : ℂ) 1, f η * (∫ ζ, diskGreen η ζ * χ ζ) =
      ∫ ζ in ball (0 : ℂ) 1, χ ζ * greenPotD f ζ := by
  set D := ball (0 : ℂ) 1
  set μD := volume.restrict D
  have hinner : ∀ η, (∫ ζ, diskGreen η ζ * χ ζ) = ∫ ζ in D, diskGreen η ζ * χ ζ := by
    intro η
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro ζ hζ; simp [hχs ζ hζ]
  simp_rw [hinner]
  set F : ℂ × ℂ → ℝ := fun p => f p.1 * (diskGreen p.1 p.2 * χ p.2)
  have hFm : StronglyMeasurable F :=
    (hfm.comp_measurable measurable_fst).mul ((measurable_diskGreen.stronglyMeasurable).mul
      (hχ.stronglyMeasurable.comp_measurable measurable_snd))
  have hK := fun η (hη : η ∈ D) => integral_abs_diskGreen_le (mem_ball_zero_iff.1 hη).le
  set K := √(volume.real D) * √greenL2Const
  have hMχ : 0 ≤ Mχ := (abs_nonneg _).trans (hχb 0)
  have hfint : Integrable f μD := hf.integrable (by norm_num)
  have hGint : ∀ η ∈ D, Integrable (fun ζ => diskGreen η ζ) μD := fun η hη =>
    (memLp_diskGreen (mem_ball_zero_iff.1 hη).le).integrable (by norm_num)
  have hFint : Integrable F (μD.prod μD) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
      refine ((hGint η hη).mul_bdd hχ.aestronglyMeasurable (c := Mχ)
        (Eventually.of_forall fun ζ => by simpa using hχb ζ)).const_mul (f η)
    · refine Integrable.mono' (hfint.norm.mul_const (Mχ * K)) ?_ ?_
      · exact (hFm.norm.integral_prod_right' (ν := μD)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        calc ∫ ζ, ‖F (η, ζ)‖ ∂μD ≤ ∫ ζ, ‖f η‖ * (Mχ * |diskGreen η ζ|) ∂μD := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (((hGint η hη).abs.const_mul Mχ).const_mul _) (Eventually.of_forall fun ζ => ?_)
              simp only [F, norm_mul, Real.norm_eq_abs]
              rw [mul_comm (|diskGreen η ζ|) (|χ ζ|)]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hχb ζ) (abs_nonneg _)) (abs_nonneg _)
          _ = ‖f η‖ * (Mχ * ∫ ζ in D, |diskGreen η ζ|) := by
              rw [integral_const_mul, integral_const_mul]
          _ ≤ ‖f η‖ * (Mχ * K) := by
              gcongr
              exact hK η hη
  have hswap := integral_integral_swap (μ := μD) (ν := μD) (f := fun η ζ => F (η, ζ)) hFint
  simp only [F] at hswap
  calc ∫ η in D, f η * ∫ ζ in D, diskGreen η ζ * χ ζ
      = ∫ η in D, ∫ ζ in D, f η * (diskGreen η ζ * χ ζ) := by
        congr 1; funext η; rw [integral_const_mul]
    _ = ∫ ζ in D, ∫ η in D, f η * (diskGreen η ζ * χ ζ) := hswap
    _ = ∫ ζ in D, χ ζ * greenPotD f ζ := by
        congr 1; funext ζ
        unfold greenPotD
        rw [← integral_const_mul]
        congr 1; funext η
        rw [diskGreen_symm η ζ]; ring
