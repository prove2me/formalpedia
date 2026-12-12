-- Prove2me | solution 1 for SymBoolFunc.norm_div_reverse_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:06.94461+00:00
-- url     : https://prove2.me/submissions/2a457961-d8c3-408d-bc0e-565b4a872af4

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays

section

protected theorem Multiset.norm_prod {α : Type*} [SeminormedCommRing α] [NormMulClass α]
    [NormOneClass α] (s : Multiset α) : ‖s.prod‖ = (s.map norm).prod :=
  map_multiset_prod (normHom.toMonoidHom : α →* ℝ) _

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem sq_norm_eq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset
open scoped ComplexConjugate Real

theorem norm_sq_green_num (R : ℝ) (z b : ℂ) :
    ‖(R : ℂ) ^ 2 - conj b * z‖ ^ 2 =
      R ^ 2 * ‖z - b‖ ^ 2 + (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) := by
  have hR : (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hR, sq_norm_eq_re_im, sq_norm_eq_re_im, sq_norm_eq_re_im, sq_norm_eq_re_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

open MeasureTheory

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped Real Interval

theorem eval_reverse_eq (P : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    P.reverse.eval z = z ^ P.natDegree * P.eval z⁻¹ := by
  let _ := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ P
  rw [invOf_eq_inv, inv_inv] at h
  change P.reverse.eval z * z⁻¹ ^ P.natDegree = P.eval z⁻¹ at h
  rw [← h, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]

open scoped ComplexConjugate

theorem eval_reverse_eq_prod {P : ℂ[X]} (hPm : P.Monic) (z : ℂ) :
    P.reverse.eval z = (P.roots.map fun a ↦ 1 - a * z).prod := by
  have hP := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm
    IsAlgClosed.card_roots_eq_natDegree
  by_cases hz : z = 0
  · subst hz
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hPm.leadingCoeff]
    simp
  have hev : P.eval z⁻¹ = (P.roots.map fun a ↦ z⁻¹ - a).prod := by
    conv_lhs => rw [← hP]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  rw [eval_reverse_eq P hz, hev, ← IsAlgClosed.card_roots_eq_natDegree]
  calc z ^ Multiset.card P.roots * (P.roots.map fun a ↦ z⁻¹ - a).prod
      = (P.roots.map fun _ ↦ z).prod * (P.roots.map fun a ↦ z⁻¹ - a).prod := by
        rw [Multiset.map_const', Multiset.prod_replicate]
    _ = (P.roots.map fun a ↦ z * (z⁻¹ - a)).prod := (Multiset.prod_map_mul).symm
    _ = _ := by
        congr 1
        refine Multiset.map_congr rfl fun a _ ↦ ?_
        field_simp

theorem differentiableOn_multiset_prod {s : Multiset ℂ} {f : ℂ → ℂ → ℂ} {U : Set ℂ}
    (h : ∀ a ∈ s, DifferentiableOn ℂ (f a) U) :
    DifferentiableOn ℂ (fun w ↦ (s.map fun a ↦ f a w).prod) U := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

/-- The Blaschke bound: if `|N/D| ≤ E₀` on `|w| = R₀`, where `D = P.reverse` has its zeros
`1/a` inside, then `|N/D| ≤ E₀ e^{∑ g(z, 1/a)}` inside. -/
theorem norm_div_reverse_le__sol {N P : ℂ[X]} (hPm : P.Monic) {R₀ E₀ : ℝ} (hR₀ : 0 < R₀)
    (hb : ∀ a ∈ P.roots, R₀⁻¹ < ‖a‖)
    (hE : ∀ w : ℂ, ‖w‖ = R₀ → ‖N.eval w / P.reverse.eval w‖ ≤ E₀)
    {z : ℂ} (hz : ‖z‖ < R₀) (hzb : ∀ a ∈ P.roots, z ≠ a⁻¹) :
    ‖N.eval z / P.reverse.eval z‖ ≤
      E₀ * Real.exp ((P.roots.map fun a ↦ greenTerm R₀ z a⁻¹).sum) := by
  set s := P.roots with hs
  have ha0 : ∀ a ∈ s, a ≠ 0 := fun a ha h ↦ by
    have := hb a ha; rw [h, norm_zero] at this; linarith [inv_pos.mpr hR₀]
  have hbR : ∀ a ∈ s, ‖a⁻¹‖ < R₀ := fun a ha ↦ by
    rw [norm_inv]; exact (inv_lt_comm₀ (norm_pos_iff.mpr (ha0 a ha)) hR₀).mpr (hb a ha)
  have hden : ∀ a ∈ s, ∀ w : ℂ, ‖w‖ ≤ R₀ → (R₀ : ℂ) ^ 2 - conj a⁻¹ * w ≠ 0 := by
    intro a ha w hw h
    have h2 : conj a⁻¹ * w = (R₀ : ℂ) ^ 2 := (sub_eq_zero.mp h).symm
    have h3 := congrArg norm h2
    rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR₀] at h3
    have h4 : ‖a⁻¹‖ * ‖w‖ ≤ ‖a⁻¹‖ * R₀ := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    have h5 : ‖a⁻¹‖ * R₀ < R₀ * R₀ := mul_lt_mul_of_pos_right (hbR a ha) hR₀
    nlinarith
  set H : ℂ → ℂ := fun w ↦ N.eval w *
    (s.map fun a ↦ -(R₀ : ℂ) / (a * ((R₀ : ℂ) ^ 2 - conj a⁻¹ * w))).prod with hH
  have hHd : DifferentiableOn ℂ H (Metric.closedBall 0 R₀) := by
    refine (N.differentiable.differentiableOn).mul (differentiableOn_multiset_prod fun a ha ↦ ?_)
    refine DifferentiableOn.div (differentiableOn_const _) ?_ ?_
    · exact (differentiableOn_const _).mul
        ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
    · intro w hw
      exact mul_ne_zero (ha0 a ha) (hden a ha w (by simpa using hw))
  set B : ℂ → ℂ := fun w ↦
    (s.map fun a ↦ (R₀ : ℂ) * (w - a⁻¹) / ((R₀ : ℂ) ^ 2 - conj a⁻¹ * w)).prod with hB
  have hid : ∀ w : ℂ, ‖w‖ ≤ R₀ → (∀ a ∈ s, w ≠ a⁻¹) →
      N.eval w / P.reverse.eval w * B w = H w := by
    intro w hw hwb
    rw [eval_reverse_eq_prod hPm]
    simp only [hB, hH]
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Multiset.prod_map_div]
    congr 1
    congr 1
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    have h1 : 1 - a * w ≠ 0 := by
      intro h
      apply hwb a ha
      field_simp [ha0 a ha]
      linear_combination -h
    have h2 := hden a ha w hw
    have h3 := ha0 a ha
    have e : w - a⁻¹ = -(1 - a * w) / a := by field_simp; ring
    rw [e]
    generalize (R₀ : ℂ) ^ 2 - conj a⁻¹ * w = Dn at h2 ⊢
    field_simp
  have hB1 : ∀ w : ℂ, ‖w‖ = R₀ → ‖B w‖ = 1 := by
    intro w hw
    simp only [hB]
    rw [Multiset.norm_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    simp only [Function.comp_apply]
    have hpos : 0 < ‖(R₀ : ℂ) ^ 2 - conj a⁻¹ * w‖ := norm_pos_iff.mpr (hden a ha w hw.le)
    rw [norm_div, div_eq_one_iff_eq hpos.ne', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR₀]
    have hg := norm_sq_green_num R₀ w a⁻¹
    rw [hw, sub_self, mul_zero, add_zero] at hg
    have : (R₀ * ‖w - a⁻¹‖) ^ 2 = ‖(R₀ : ℂ) ^ 2 - conj a⁻¹ * w‖ ^ 2 := by rw [hg]; ring
    exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp this
  have hHbound : ∀ w : ℂ, ‖w‖ ≤ R₀ → ‖H w‖ ≤ E₀ := by
    intro w hw
    have hd : DiffContOnCl ℂ H (Metric.ball 0 R₀) := by
      rw [← closure_ball (0 : ℂ) hR₀.ne'] at hHd
      exact hHd.diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd
      (fun u hu ↦ ?_) (by rw [closure_ball (0 : ℂ) hR₀.ne']; simpa using hw)
    rw [frontier_ball (0 : ℂ) hR₀.ne', mem_sphere_zero_iff_norm] at hu
    have hub : ∀ a ∈ s, u ≠ a⁻¹ := fun a ha h ↦ by
      have := hbR a ha; rw [← h, hu] at this; exact lt_irrefl _ this
    rw [← hid u hu.le hub, norm_mul, hB1 u hu, mul_one]
    exact hE u hu
  have hBz : B z ≠ 0 := by
    simp only [hB]
    refine Multiset.prod_ne_zero fun h ↦ ?_
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp h
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hR₀.ne' (by exact_mod_cast h2)
      · exact hzb a ha (sub_eq_zero.mp h2)
    · exact hden a ha z hz.le h1
  have hval : ‖N.eval z / P.reverse.eval z‖ = ‖H z‖ / ‖B z‖ := by
    rw [← hid z hz.le hzb, norm_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hBz)]
  have hinv : ‖B z‖⁻¹ = Real.exp ((s.map fun a ↦ greenTerm R₀ z a⁻¹).sum) := by
    rw [Real.exp_multiset_sum, Multiset.map_map]
    simp only [hB]
    rw [Multiset.norm_prod, Multiset.map_map, ← Multiset.prod_map_inv]
    congr 1
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    simp only [Function.comp_apply, greenTerm]
    have hne : ((R₀ : ℂ) ^ 2 - conj a⁻¹ * z) / (R₀ * (z - a⁻¹)) ≠ 0 :=
      div_ne_zero (hden a ha z hz.le)
        (mul_ne_zero (by exact_mod_cast hR₀.ne') (sub_ne_zero.mpr (hzb a ha)))
    rw [Real.exp_log (norm_pos_iff.mpr hne), ← norm_inv, inv_div]
  rw [hval, div_eq_mul_inv, hinv]
  exact mul_le_mul_of_nonneg_right (hHbound z hz.le) (Real.exp_pos _).le

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.norm_div_reverse_le__sol := @SymBoolFunc.norm_div_reverse_le__sol
