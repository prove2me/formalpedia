-- Prove2me | solution 1 for TiltedCvx.Supplement.theorem_18
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:31:31.673731+00:00
-- url     : https://prove2.me/submissions/8fe070c9-43cd-4934-92db-d55179b3842a

import Definitions.hex_e0.hex_d7.Def_TiltedCvx_Supplement_binMean
import Definitions.hex_bd.hex_dc.Def_TiltedCvx_TiltDefined
import Definitions.hex_df.hex_c3.Def_TiltedCvx_psi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_79.hex_7a.Def_TiltedCvx_TiltedSecant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option autoImplicit false

namespace TiltedCvx.Supplement

theorem binMean_at_zero (g a b : ℝ) : b ≤ binMean g 0 a b := by
  by_cases hg : g = 0
  · simpa [binMean, hg] using (le_max_right a b)
  · by_cases hab : a ≤ b <;> simp [binMean, hg, hab]

theorem binMean_at_one (g a b : ℝ) : a ≤ binMean g 1 a b := by
  by_cases hg : g = 0
  · simpa [binMean, hg] using (le_max_left a b)
  · by_cases hab : a ≤ b <;> simp [binMean, hg, hab]

theorem binMean_self_interior (g l a : ℝ)
    (hg0 : 0 ≤ g) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    binMean g l a a = a := by
  by_cases hg : g = 0
  · simp [binMean, hg]
  · have hd : g * l + (1 - l) ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hg0 hl0) (sub_pos.mpr hl1))
    simp only [binMean, if_neg hg, if_pos (le_refl a)]
    apply (div_eq_iff hd).2
    rw [← add_mul, mul_comm]

theorem psi_zero_real_iff (s t : ℝ) :
    (TiltedCvx.TiltDefined 0 (s : EReal) →
      TiltedCvx.psi 0 (s : EReal) ≤ (t : EReal)) ↔ s ≤ 0 ∨ 0 ≤ t := by
  by_cases hs : 0 < s
  · simp [TiltedCvx.TiltDefined, TiltedCvx.psi, hs, ne_of_gt hs, not_le.mpr hs]
  · have hle : s ≤ 0 := le_of_not_gt hs
    by_cases hz : s = 0
    · simp [TiltedCvx.TiltDefined, TiltedCvx.psi, hz]
    · have hlt : s < 0 := (lt_or_eq_of_le hle).resolve_right hz
      simp [TiltedCvx.TiltDefined, TiltedCvx.psi, hs, hlt, hle]

theorem scalar_zero (l r a b c : ℝ)
    (hl : 0 < l) (hl1 : l < 1) (hr : 0 < r) :
    (TiltedCvx.TiltDefined 0 (((c - b) / (l * r) : ℝ) : EReal) →
      TiltedCvx.psi 0 (((c - b) / (l * r) : ℝ) : EReal) ≤
        (((a - c) / ((1 - l) * r) : ℝ) : EReal)) ↔ c ≤ max a b := by
  rw [psi_zero_real_iff, div_le_iff₀ (mul_pos hl hr),
    le_div_iff₀ (mul_pos (sub_pos.mpr hl1) hr)]
  simp only [zero_mul, sub_nonpos, sub_nonneg, le_max_iff]
  exact or_comm

end TiltedCvx.Supplement

set_option autoImplicit false
set_option maxHeartbeats 2000000

open TiltedCvx TiltedCvx.Supplement

namespace Theorem18Proof

theorem mean_eq_max (g l a b : ℝ) (hg : 0 < g) (hg1 : g ≤ 1)
    (hl : 0 < l) (hl1 : l < 1) :
    binMean g l a b =
      max ((g*l*a+(1-l)*b)/(g*l+(1-l)))
          ((l*a+g*(1-l)*b)/(l+g*(1-l))) := by
  have hg0 : g ≠ 0 := ne_of_gt hg
  have hdA : 0 < g*l+(1-l) := add_pos (mul_pos hg hl) (sub_pos.mpr hl1)
  have hdB : 0 < l+g*(1-l) := add_pos hl (mul_pos hg (sub_pos.mpr hl1))
  have hp : 0 ≤ (1-g)*(1+g)*l*(1-l) :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hg1) (by linarith)) hl.le)
      (sub_nonneg.mpr hl1.le)
  by_cases hab : a ≤ b
  · have hBA :
        (l*a+g*(1-l)*b)/(l+g*(1-l)) ≤
          (g*l*a+(1-l)*b)/(g*l+(1-l)) := by
      apply (div_le_div_iff₀ hdB hdA).mpr
      have hh := mul_nonneg hp (sub_nonneg.mpr hab)
      nlinarith only [hh]
    rw [binMean, if_neg hg0, if_pos hab, max_eq_left hBA]
  · have hAB :
        (g*l*a+(1-l)*b)/(g*l+(1-l)) ≤
          (l*a+g*(1-l)*b)/(l+g*(1-l)) := by
      apply (div_le_div_iff₀ hdA hdB).mpr
      have hh := mul_nonneg hp (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hab)))
      nlinarith only [hh]
    rw [binMean, if_neg hg0, if_neg hab, max_eq_right hAB]

theorem slope_iff (l r k h a b c : ℝ)
    (hl : 0 < l) (hl1 : l < 1) (hr : 0 < r) :
    k * ((c-b)/(l*r)) ≤ h * ((a-c)/((1-l)*r)) ↔
      k*(1-l)*(c-b) ≤ h*l*(a-c) := by
  rw [← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos hl hr) (mul_pos (sub_pos.mpr hl1) hr)]
  have heq1 : k*(c-b)*((1-l)*r) = (k*(1-l)*(c-b))*r := by ring
  have heq2 : h*(a-c)*(l*r) = (h*l*(a-c))*r := by ring
  rw [heq1, heq2, mul_le_mul_iff_of_pos_right hr]

theorem scalar_pos (g l r a b c : ℝ)
    (hg : 0 < g) (hg1 : g ≤ 1) (hl : 0 < l) (hl1 : l < 1) (hr : 0 < r) :
    (TiltDefined g (((c-b)/(l*r) : ℝ) : EReal) →
      psi g (((c-b)/(l*r) : ℝ) : EReal) ≤
        (((a-c)/((1-l)*r) : ℝ) : EReal)) ↔
      c ≤ binMean g l a b := by
  have hg0 : g ≠ 0 := ne_of_gt hg
  have hdA : 0 < g*l+(1-l) := add_pos (mul_pos hg hl) (sub_pos.mpr hl1)
  have hdB : 0 < l+g*(1-l) := add_pos hl (mul_pos hg (sub_pos.mpr hl1))
  have hleft :
      g*((c-b)/(l*r)) ≤ (a-c)/((1-l)*r) ↔
        c ≤ (l*a+g*(1-l)*b)/(l+g*(1-l)) := by
    calc
      (g*((c-b)/(l*r)) ≤ (a-c)/((1-l)*r)) ↔
          g*(1-l)*(c-b) ≤ l*(a-c) := by
        simpa only [one_mul] using slope_iff l r g 1 a b c hl hl1 hr
      _ ↔ c ≤ (l*a+g*(1-l)*b)/(l+g*(1-l)) := by
        rw [le_div_iff₀ hdB]
        constructor <;> intro h <;> nlinarith only [h]
  have hright :
      g⁻¹*((c-b)/(l*r)) ≤ (a-c)/((1-l)*r) ↔
        c ≤ (g*l*a+(1-l)*b)/(g*l+(1-l)) := by
    calc
      (g⁻¹*((c-b)/(l*r)) ≤ (a-c)/((1-l)*r)) ↔
          (c-b)/(l*r) ≤ g*((a-c)/((1-l)*r)) := by
        constructor
        · intro h
          have hh := mul_le_mul_of_nonneg_left h hg.le
          simpa only [← mul_assoc, mul_inv_cancel₀ hg0, one_mul] using hh
        · intro h
          have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hg.le)
          simpa only [← mul_assoc, inv_mul_cancel₀ hg0, one_mul] using hh
      _ ↔ (1-l)*(c-b) ≤ g*l*(a-c) := by
        simpa only [one_mul] using slope_iff l r 1 g a b c hl hl1 hr
      _ ↔ c ≤ (g*l*a+(1-l)*b)/(g*l+(1-l)) := by
        rw [le_div_iff₀ hdA]
        constructor <;> intro h <;> nlinarith only [h]
  have hcast :
      (TiltDefined g (((c-b)/(l*r) : ℝ) : EReal) →
        psi g (((c-b)/(l*r) : ℝ) : EReal) ≤
          (((a-c)/((1-l)*r) : ℝ) : EReal)) ↔
      (g*((c-b)/(l*r)) ≤ (a-c)/((1-l)*r) ∨
        g⁻¹*((c-b)/(l*r)) ≤ (a-c)/((1-l)*r)) := by
    simp [TiltDefined, psi, hg0, min_le_iff, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
  rw [hcast, hleft, hright, or_comm, ← le_max_iff, mean_eq_max g l a b hg hg1 hl hl1]

end Theorem18Proof

set_option autoImplicit false

namespace TiltedCvx.Supplement

theorem mix_sub_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y z : E) (l : ℝ) (hl : 0 ≤ l) :
    ‖l • y + (1 - l) • z - z‖ = l * ‖y - z‖ := by
  have heq : l • y + (1 - l) • z - z = l • (y - z) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]

theorem sub_mix_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y z : E) (l : ℝ) (hl : l ≤ 1) :
    ‖y - (l • y + (1 - l) • z)‖ = (1 - l) * ‖y - z‖ := by
  have heq : y - (l • y + (1 - l) • z) = (1 - l) • (y - z) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]

end TiltedCvx.Supplement


namespace Theorem18Proof

theorem scalar_all (g l r a b c : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hl : 0 < l) (hl1 : l < 1) (hr : 0 < r) :
    (TiltedCvx.TiltDefined g (((c-b)/(l*r) : ℝ) : EReal) →
      TiltedCvx.psi g (((c-b)/(l*r) : ℝ) : EReal) ≤
        (((a-c)/((1-l)*r) : ℝ) : EReal)) ↔
      c ≤ TiltedCvx.Supplement.binMean g l a b := by
  rcases eq_or_lt_of_le hg0 with hz | hg
  · subst g
    simpa [TiltedCvx.Supplement.binMean] using
      TiltedCvx.Supplement.scalar_zero l r a b c hl hl1 hr
  · exact scalar_pos g l r a b c hg hg1 hl hl1 hr

end Theorem18Proof

open TiltedCvx TiltedCvx.Supplement

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (f : E → EReal)
    (hbot : ∀ x, f x ≠ ⊥) :
    TiltedCvx.TiltedSecant γ f ↔
      ∀ y ∈ TiltedCvx.effDom f, ∀ z ∈ TiltedCvx.effDom f, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
        f (l • y + (1-l) • z) ≤
          ((binMean γ l (f y).toReal (f z).toReal : ℝ) : EReal) := by
  constructor
  · intro h y hy z hz l hl0 hl1
    have hyfinite : ((f y).toReal : EReal) = f y :=
      EReal.coe_toReal hy.1 hy.2
    have hzfinite : ((f z).toReal : EReal) = f z :=
      EReal.coe_toReal hz.1 hz.2
    by_cases hlzero : l = 0
    · subst l
      simpa only [zero_smul, sub_zero, one_smul, zero_add, hzfinite] using
        EReal.coe_le_coe_iff.mpr (binMean_at_zero γ (f y).toReal (f z).toReal)
    by_cases hlone : l = 1
    · subst l
      simpa only [one_smul, sub_self, zero_smul, add_zero, hyfinite] using
        EReal.coe_le_coe_iff.mpr (binMean_at_one γ (f y).toReal (f z).toReal)
    have hl : 0 < l := (lt_or_eq_of_le hl0).resolve_right (Ne.symm hlzero)
    have hl' : l < 1 := (lt_or_eq_of_le hl1).resolve_right hlone
    by_cases hyz : y = z
    · subst z
      have hmix : l • y + (1-l) • y = y := by
        have hs : l+(1-l) = 1 := by ring
        rw [← add_smul, hs, one_smul]
      rw [hmix, binMean_self_interior γ l (f y).toReal hγ0 hl0 hl', hyfinite]
    · have hx := h y hy z hz hyz l hl hl'
      have hr : 0 < ‖y-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
      have hn₁ := mix_sub_norm y z l hl0
      have hn₂ := sub_mix_norm y z l hl1
      have hs :
          TiltDefined γ ((((f (l • y + (1-l) • z)).toReal - (f z).toReal) /
              (l * ‖y-z‖) : ℝ) : EReal) →
          psi γ ((((f (l • y + (1-l) • z)).toReal - (f z).toReal) /
              (l * ‖y-z‖) : ℝ) : EReal) ≤
            ((((f y).toReal - (f (l • y + (1-l) • z)).toReal) /
              ((1-l) * ‖y-z‖) : ℝ) : EReal) := by
        simpa only [hn₁, hn₂] using hx.2
      have hreal := (Theorem18Proof.scalar_all γ l ‖y-z‖ (f y).toReal
        (f z).toReal (f (l • y + (1-l) • z)).toReal hγ0 hγ1 hl hl' hr).mp hs
      have hcast := EReal.coe_le_coe_iff.mpr hreal
      simpa only [EReal.coe_toReal hx.1.1 hx.1.2] using hcast
  · intro h
    intro y hy z hz hyz l hl hl1
    have hJ := h y hy z hz l hl.le hl1.le
    have hxT : f (l • y + (1-l) • z) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hJ (EReal.coe_lt_top _))
    have hxB := hbot (l • y + (1-l) • z)
    have hx : l • y + (1-l) • z ∈ effDom f := ⟨hxT, hxB⟩
    refine ⟨hx, ?_⟩
    have hreal : (f (l • y + (1-l) • z)).toReal ≤
        binMean γ l (f y).toReal (f z).toReal := by
      apply EReal.coe_le_coe_iff.mp
      simpa only [EReal.coe_toReal hxT hxB] using hJ
    have hr : 0 < ‖y-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
    have hs := (Theorem18Proof.scalar_all γ l ‖y-z‖ (f y).toReal
      (f z).toReal (f (l • y + (1-l) • z)).toReal hγ0 hγ1 hl hl1 hr).mpr hreal
    have hn₁ := mix_sub_norm y z l hl.le
    have hn₂ := sub_mix_norm y z l hl1.le
    simpa only [hn₁, hn₂] using hs
