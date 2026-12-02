-- Prove2me | solution 1 for DeGiorgi.w11_ae_eq_ac_representative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:57:33.575656+00:00
-- url     : https://prove2.me/submissions/599f8e01-1c9d-484c-a3d6-cd1fe0d42e88

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
import Theorems.hex_cc.hex_38.Thm_DeGiorgi_du_bois_reymond
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub

section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem contDiff_ac {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    AbsolutelyContinuousOnInterval φ a b := by
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_uIcc.exists_isMaxOn
    (nonempty_uIcc) ((hφ.continuous_deriv le_rfl).nnnorm.continuousOn)
  exact (Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_uIcc a b)
    (fun x _ => (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun x hx => hx₀_max hx)).absolutelyContinuousOnInterval
private lemma setIntegral_Ioo_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc
private lemma integrableOn_Ioo_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b) volume) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rwa [IntegrableOn, ← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc]
private theorem integrableOn_Icc_of_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    IntegrableOn g (Icc a b) volume := by
  rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
private theorem integrable_primitive {a b : ℝ} (_hab : a < b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    IntegrableOn (fun x => ∫ t in a..x, g t) (Ioo a b) volume := by
  have hcont := intervalIntegral.continuousOn_primitive (μ := volume) (integrableOn_Icc_of_Ioo hg)
  have hcont' : ContinuousOn (fun x => ∫ t in a..x, g t) (Icc a b) :=
    hcont.congr (fun x hx => by simp only [intervalIntegral.integral_of_le hx.1])
  exact (hcont'.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
private theorem ac_ibp_step {a b : ℝ} (hab : a < b) {g φ : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : tsupport φ ⊆ Ioo a b) :
    ∫ x in a..b, (∫ t in a..x, g t) * deriv φ x =
      -(∫ x in a..b, g x * φ x) := by
  have hg_ii : IntervalIntegrable g volume a b :=
    (uIcc_of_le hab.le ▸ integrableOn_Icc_of_Ioo hg).intervalIntegrable
  have hF_ac := hg_ii.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  have ibp := hF_ac.integral_mul_deriv_eq_deriv_mul (contDiff_ac (hφ.of_le (by norm_cast)))
  have hFa : (∫ t in a..a, g t) = 0 := intervalIntegral.integral_same
  have hφb : φ b = 0 := by
    by_contra h; exact lt_irrefl b (hφ_supp (subset_tsupport φ h)).2
  have hφa : φ a = 0 := by
    by_contra h; exact lt_irrefl a (hφ_supp (subset_tsupport φ h)).1
  rw [ibp, hFa, hφb, hφa, mul_zero, zero_mul, sub_zero, zero_sub]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hg_ii.ae_hasDerivAt_integral] with x hx hx_mem
  rw [(hx (uIoc_subset_uIcc hx_mem) a left_mem_uIcc).deriv]
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {a b : ℝ} (hab : a < b) {u g : ℝ → ℝ}
    (hu : IntegrableOn u (Ioo a b) volume)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in Ioo a b, u x * deriv φ x = -∫ x in Ioo a b, g x * φ x) :
    ∃ C : ℝ, u =ᵐ[volume.restrict (Ioo a b)]
      fun x => C + ∫ t in a..x, g t := by
  set F := fun x => ∫ t in a..x, g t
  have h_uF_test : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in Ioo a b, (u x - F x) * deriv φ x = 0 := by
    intro φ hφ hφ_cs hφ_supp
    -- Convert set integral on Ioo to interval integral (they agree for volume)
    have conv := setIntegral_Ioo_eq_interval hab.le
    rw [conv]; simp_rw [sub_mul]
    -- Split ∫(u*φ' - F*φ') = ∫u*φ' - ∫F*φ'
    have hu_ii : IntervalIntegrable (fun x => u x * deriv φ x) volume a b :=
      integrableOn_Ioo_intervalIntegrable hab.le
        ((hu.bdd_mul (hφ.continuous_deriv (by norm_cast)).aestronglyMeasurable.restrict
          (ae_of_all _ fun x => (hφ_cs.deriv.exists_bound_of_continuous
            (hφ.continuous_deriv (by norm_cast))).choose_spec x)).congr
          (ae_of_all _ fun x => by ring))
    have hF_ii : IntervalIntegrable (fun x => (∫ t in a..x, g t) * deriv φ x) volume a b := by
      apply integrableOn_Ioo_intervalIntegrable hab.le
      have hcont := (intervalIntegral.continuousOn_primitive (μ := volume)
        (integrableOn_Icc_of_Ioo hg)).congr
        (fun x hx => by show ∫ t in a..x, g t = _; rw [intervalIntegral.integral_of_le hx.1])
      exact (hcont.mul (hφ.continuous_deriv (by norm_cast)).continuousOn).integrableOn_compact
        isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    rw [intervalIntegral.integral_sub hu_ii hF_ii,
        ← conv, hweak φ hφ hφ_cs hφ_supp, conv, ac_ibp_step hab hg hφ hφ_supp]; ring
  obtain ⟨D, hD⟩ := du_bois_reymond hab
    (hu.sub (integrable_primitive hab hg))
    h_uF_test
  exact ⟨D, hD.mono (fun x hx => by simp at hx; linarith)⟩
end DeGiorgi
