-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:24:09.190747+00:00
-- url     : https://prove2.me/submissions/eeec5bed-a728-4cbc-8454-97b2ce3f0c15

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_c2.hex_f4.Thm_GlobalTheory_Chamber_DampedCone_orthant
import Theorems.hex_b8.hex_da.Thm_GlobalTheory_Chamber_DampedCone_volume_eq_smul_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (V : Submodule ℝ (A0 k)) (f g : ι → A0 k) (Z l m : A0 k)
    (hZ : Z ∈ V) (hg : ∀ i, g i ∈ V) (hdim : Fintype.card ι = Module.finrank ℝ V)
    (h0 : ∀ i j, i ≠ j → ⟪f i, g j⟫_ℝ = 0) (h1 : ∀ i, 0 < ⟪f i, g i⟫_ℝ) (hm : ∀ i, 0 < ⟪m, g i⟫_ℝ)
    (F : V → ℂ) (hF : ∀ H : V, (∀ i, 0 < ⟪f i, H - Z⟫_ℝ) → F H = eLC l m H)
    (hF' : ∀ H : V, ¬ (∀ i, 0 < ⟪f i, H - Z⟫_ℝ) → F H = 0) :
    Integrable F ∧ ∫ H, F H = (√(Matrix.gram ℝ g).det : ℝ) *
      (∏ i, -(Complex.I * (⟪l, g i⟫_ℝ : ℝ) - (⟪m, g i⟫_ℝ : ℝ))⁻¹) * eLC l m Z := by
  have key : ∀ (t : ι → ℝ) i, ⟪f i, ∑ j, t j • g j⟫_ℝ = t i * ⟪f i, g i⟫_ℝ := fun t i => by
    rw [inner_sum, sum_eq_single i (fun j _ h => by rw [real_inner_smul_right, h0 i j h.symm, mul_zero]) (by simp),
      real_inner_smul_right]
  let g' : ι → V := fun i => ⟨g i, hg i⟩
  have li : LinearIndependent ℝ g' := Fintype.linearIndependent_iff.2 fun t ht i => by
    have := key t i
    rw [show ∑ j, t j • g j = 0 by simpa [g'] using congrArg Subtype.val ht, inner_zero_right] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (h1 i).ne'
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range g') := (li.span_eq_top_of_card_eq_finrank' hdim).ge
  let b : Module.Basis ι ℝ V := Module.Basis.mk li sp
  have hb : ∀ t : ι → ℝ, ((b.equivFunL.symm t : V) : A0 k) = ∑ j, t j • g j := fun t => by
    show ((b.equivFun.symm t : V) : A0 k) = _
    simp [b, g', Module.Basis.equivFun_symm_apply]
  have hgram : Matrix.gram ℝ b = Matrix.gram ℝ g := by
    ext i j
    simp [b, g']
  let c : ι → ℂ := fun i => Complex.I * (⟪l, g i⟫_ℝ : ℝ) - (⟪m, g i⟫_ℝ : ℝ)
  obtain ⟨i1, i2⟩ := orthant c fun i => by simpa [c] using hm i
  let e : (ι → ℝ) ≃ᵐ V := b.equivFunL.symm.toHomeomorph.toMeasurableEquiv
  have hv : (volume : Measure V) = ENNReal.ofReal (√(Matrix.gram ℝ g).det) • Measure.map e volume := by
    rw [← hgram]; exact volume_eq_smul_map b
  have hFe : ∀ t, F (⟨Z, hZ⟩ + e t) =
      (∏ i, (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => Complex.exp (c i * s)) (t i)) * eLC l m Z := fun t => by
    have he : ((⟨Z, hZ⟩ + e t : V) : A0 k) = Z + ∑ j, t j • g j := congrArg (Z + ·) (hb t)
    by_cases ht : ∀ i, 0 < t i
    · rw [hF _ fun i => by rw [he, add_sub_cancel_left, key]; exact mul_pos (ht i) (h1 i), he,
        prod_congr rfl fun i _ => Set.indicator_of_mem (s := Set.Ioi 0) (ht i) _, ← Complex.exp_sum, eLC, eLC, ← Complex.exp_add]
      congr 1
      simp only [c, inner_add_right, inner_sum, real_inner_smul_right, sub_mul, sum_sub_distrib]
      push_cast
      simp only [mul_add, mul_sum]
      rw [sum_congr rfl fun i _ => mul_assoc Complex.I _ (t i : ℂ)]
      simp only [mul_comm (t _ : ℂ)]
      ring
    · rw [hF' _ fun h => ht fun i => by
        have := h i
        rw [he, add_sub_cancel_left, key] at this
        exact (mul_pos_iff_of_pos_right (h1 i)).1 this]
      obtain ⟨i, hi⟩ := not_forall.1 ht
      rw [prod_eq_zero (mem_univ i) (Set.indicator_of_notMem (show t i ∉ Set.Ioi (0 : ℝ) from hi) _), zero_mul]
  have I1 : Integrable fun H => F (⟨Z, hZ⟩ + H) := by
    rw [hv]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_equiv]
    exact (i1.mul_const _).congr (.of_forall fun t => (hFe t).symm)
  refine ⟨by simpa using I1.comp_add_left (-⟨Z, hZ⟩), ?_⟩
  rw [← integral_add_left_eq_self F ⟨Z, hZ⟩, hv, integral_smul_measure, integral_map_equiv]
  simp only [hFe]
  rw [integral_mul_const, i2, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Complex.real_smul, mul_assoc]
end GlobalTheory.Chamber.DampedCone
