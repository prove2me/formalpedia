-- Prove2me | solution 1 for HooftMonopole.energy_hedgehog_eq
-- status  : ACCEPTED   (prove)
-- author  : @steinfurt
-- created : 2026-12-11T20:19:53.388915+00:00
-- url     : https://prove2.me/submissions/34467fd6-81c5-44b4-9852-e44c1a3fbe0b

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial
import Theorems.hex_89.hex_6e.Thm_HooftMonopole_hedgehog_energyDensity

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

namespace HooftMonopole

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Profiles differentiable, unconditionally -/

lemma sum_smul_single_apply' (c : Fin 3 → ℝ) (b : Fin 3) :
    (∑ a : Fin 3, c a • EuclideanSpace.single a (1 : ℝ)) b = c b := by
  show (WithLp.ofLp (∑ a : Fin 3, c a • EuclideanSpace.single a (1 : ℝ))) b = c b
  rw [WithLp.ofLp_sum]
  simp [Finset.sum_apply, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply,
    mul_ite, ite_mul, Finset.sum_ite_eq, Finset.mem_univ]

lemma hedgehogGauge_apply' (w : ℝ → ℝ) (i : Fin 3) (x : Space) (a : Fin 3) :
    hedgehogGauge w i x a = w ‖x‖ * ∑ b : Fin 3, levi i a b * x b := by
  simp only [hedgehogGauge, PiLp.smul_apply, smul_eq_mul]
  rw [sum_smul_single_apply']

lemma higgs_profile' (q : ℝ → ℝ) {x : Space} (hx : x ≠ 0)
    (h : ContDiff ℝ (⊤ : ℕ∞) (hedgehogHiggs q)) : DifferentiableAt ℝ q ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set e : Space := EuclideanSpace.single 0 (1 : ℝ) with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have hinner : innerSL ℝ e e = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, he1]
    norm_num
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s • e) := contDiff_id.smul contDiff_const
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => hedgehogHiggs q (s • e)) := h.comp hlin
  have hval : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ => innerSL ℝ e (hedgehogHiggs q (s • e))) :=
    (innerSL ℝ e).contDiff.comp hcomp
  have hval' : (fun s : ℝ => innerSL ℝ e (hedgehogHiggs q (s • e)))
      =ᶠ[𝓝 ‖x‖] (fun s : ℝ => s * q s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs0 : 0 < s := hs
    have hnorm : ‖s • e‖ = s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, he1, mul_one]
    calc innerSL ℝ e (hedgehogHiggs q (s • e))
        = innerSL ℝ e (q ‖s • e‖ • (s • e)) := by rw [hedgehogHiggs]
      _ = q ‖s • e‖ * (s * innerSL ℝ e e) := by
            rw [map_smul, smul_eq_mul]
            simp only [ContinuousLinearMap.map_smul, smul_eq_mul]
      _ = s * q s := by rw [hnorm, hinner]; ring
  have hg : DifferentiableAt ℝ (fun s : ℝ => s * q s) ‖x‖ :=
    hval'.differentiableAt_iff.mp (hval.contDiffAt.differentiableAt (by simp))
  have hdiv : DifferentiableAt ℝ (fun s : ℝ => (s * q s) / s) ‖x‖ :=
    hg.div differentiableAt_id hr.ne'
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  have hs0 : s ≠ 0 := ne_of_gt hs
  field_simp

lemma gauge_profile' (w : ℝ → ℝ) {x : Space} (hx : x ≠ 0)
    (h : ContDiff ℝ (⊤ : ℕ∞) (hedgehogGauge w 0)) : DifferentiableAt ℝ w ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set e1 : Space := EuclideanSpace.single 1 (1 : ℝ) with he1
  set e2 : Space := EuclideanSpace.single 2 (1 : ℝ) with he2
  have hnorm1 : ‖e1‖ = 1 := by simp [he1]
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s • e1) := contDiff_id.smul contDiff_const
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => hedgehogGauge w 0 (s • e1)) := h.comp hlin
  have hval : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ => innerSL ℝ e2 (hedgehogGauge w 0 (s • e1))) :=
    (innerSL ℝ e2).contDiff.comp hcomp
  have hval' : (fun s : ℝ => innerSL ℝ e2 (hedgehogGauge w 0 (s • e1)))
      =ᶠ[𝓝 ‖x‖] (fun s : ℝ => -(s * w s)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs0 : 0 < s := hs
    have hnorm : ‖s • e1‖ = s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hnorm1, mul_one]
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, hedgehogGauge_apply', hnorm]
    simp only [map_one, one_mul]
    rw [Finset.sum_eq_single 1]
    · simp [he1, levi]
      norm_num
      ring
    · intro b _ hb
      fin_cases b <;> simp_all [he1, levi]
    · intro h1
      exact absurd (Finset.mem_univ 1) h1
  have hg : DifferentiableAt ℝ (fun s : ℝ => -(s * w s)) ‖x‖ :=
    hval'.differentiableAt_iff.mp (hval.contDiffAt.differentiableAt (by simp))
  have hdiv : DifferentiableAt ℝ (fun s : ℝ => -(s * w s) / s) ‖x‖ :=
    hg.div differentiableAt_id hr.ne'
  have hneg : DifferentiableAt ℝ (fun s : ℝ => -w s) ‖x‖ := by
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    field_simp
  simpa using hneg.neg

end

end HooftMonopole

namespace HooftMonopole

noncomputable section

/-- The energy density of the hedgehog configuration is integrable on `ℝ³`, as a consequence of the
integrability of the radial energy density and of the spherical-coordinates formula. -/
theorem radial_energy_integrable (e lam F : ℝ) (q w : ℝ → ℝ)
    (h : IsRadialMonopole e lam F q w) :
    Integrable (energyDensity e lam F (hedgehogHiggs q) (hedgehogGauge w)) := by
  have hrad := h.2.2.1
  have hrad' : IntegrableOn
      (fun y : ℝ => y ^ (Module.finrank ℝ Space - 1) •
        radialEnergyIntegrand e lam F w q y) (Set.Ioi 0) := by
    rw [finrank_euclideanSpace_fin]
    show IntegrableOn (fun y : ℝ => y ^ 2 • radialEnergyIntegrand e lam F w q y) (Set.Ioi 0)
    simpa [smul_eq_mul] using hrad
  have hnorm : Integrable (fun x : Space => radialEnergyIntegrand e lam F w q ‖x‖) :=
    (integrable_fun_norm_addHaar (μ := volume) (E := Space)
      (f := fun y : ℝ => radialEnergyIntegrand e lam F w q y)).mpr hrad'
  refine hnorm.congr ?_
  filter_upwards [Measure.ae_ne (volume : Measure Space) (0 : Space)] with x hx
  exact (hedgehog_energyDensity e lam F q w x hx (higgs_profile' q hx h.1)
    (gauge_profile' w hx (h.2.1 0))).symm

end
end HooftMonopole

namespace HooftMonopole

noncomputable section

/-- The total energy of a hedgehog configuration is the reduced radial functional. -/
theorem energy_hedgehog_eq (e lam F : ℝ) (q w : ℝ → ℝ) (h : IsRadialMonopole e lam F q w) :
    energy e lam F (hedgehogHiggs q) (hedgehogGauge w) =
      4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * radialEnergyIntegrand e lam F w q r := by
  have hae : energyDensity e lam F (hedgehogHiggs q) (hedgehogGauge w)
      =ᵐ[volume] (fun x : Space => radialEnergyIntegrand e lam F w q ‖x‖) := by
    filter_upwards [Measure.ae_ne (volume : Measure Space) (0 : Space)] with x hx
    exact hedgehog_energyDensity e lam F q w x hx (higgs_profile' q hx h.1)
      (gauge_profile' w hx (h.2.1 0))
  rw [energy, integral_congr_ae hae]
  rw [integral_fun_norm_addHaar (μ := volume) (E := Space)
    (f := fun y : ℝ => radialEnergyIntegrand e lam F w q y), finrank_euclideanSpace_fin]
  have hvol : volume.real (Metric.ball (0 : Space) 1) = π * 4 / 3 := by
    have h : volume (Metric.ball (0 : Space) 1) = ENNReal.ofReal (π * 4 / 3) := by
      rw [EuclideanSpace.volume_ball_fin_three]
      norm_num
    rw [Measure.real_def, h, ENNReal.toReal_ofReal (by nlinarith [Real.pi_pos])]
  rw [hvol]
  have hexp : (3 - 1 : ℕ) = 2 := by norm_num
  simp only [hexp, smul_eq_mul]
  ring

end
end HooftMonopole

theorem solution (e lam F : ℝ) (q w : ℝ → ℝ)
    (h : HooftMonopole.IsRadialMonopole e lam F q w) :
    HooftMonopole.energy e lam F (HooftMonopole.hedgehogHiggs q)
        (HooftMonopole.hedgehogGauge w) =
      4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 *
        HooftMonopole.radialEnergyIntegrand e lam F w q r :=
  HooftMonopole.energy_hedgehog_eq e lam F q w h
