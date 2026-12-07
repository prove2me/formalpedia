-- Prove2me | solution 1 for ConicBlackwell.Supplement.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:54:55.714543+00:00
-- url     : https://prove2.me/submissions/6c8ba070-083e-4c69-a851-13c6e2fa93f2

import Mathlib
import Definitions.hex_76.hex_3a.Def_ApproachRegret_ToOLO_Cones
import Definitions.hex_ee.hex_84.Def_BubeckCO_PSGD_IsSubgradient
import Definitions.hex_07.hex_c9.Def_ConicBlackwell_weightedRegret
open scoped RealInnerProductSpace
open ApproachRegret.ToOLO

namespace ConicBlackwell.Supplement

/-- **Theorem 2.1**, Grand-Clément & Kroer, arXiv:2202.12277v1, p.4.
Let `X ⊂ ℝⁿ`, `Y ⊂ ℝᵐ` be convex compact sets and `F : X × Y → ℝ` convex-concave.  For any
decisions `x_t ∈ X`, `y_t ∈ Y` (`1 ≤ t ≤ T`) with `f_t ∈ ∂_xF(x_t, y_t)` and `g_t ∈ ∂_yF(x_t, y_t)`,
the uniform averages `(x̄_T, ȳ_T) = (1/T) Σ_{t=1}^T (x_t, y_t)` satisfy
`max_{y∈Y} F(x̄_T, y) − min_{x∈X} F(x, ȳ_T) ≤ (R_{T,x} + R_{T,y})/T`, where
`R_{T,x} = Σ_t ⟨f_t, x_t⟩ − min_{x∈X} Σ_t ⟨f_t, x⟩` and
`R_{T,y} = max_{y∈Y} Σ_t ⟨g_t, y⟩ − Σ_t ⟨g_t, y_t⟩` (p.4).

Formalization Note: `ℝⁿ = E n`; `F` is a function on `E n × E m` whose values off `X × Y` are
never read; convex-concave is `ConvexOn ℝ X (F · y)` for `y ∈ Y` and `ConcaveOn ℝ Y (F x ·)` for
`x ∈ X`.  `f_t ∈ ∂_xF(x_t, y_t)` is the published `BubeckCO.PSGD.IsSubgradient` relative to `X`
(it includes `x_t ∈ X`); `g_t ∈ ∂_yF(x_t, y_t)` (a supergradient of the concave `F(x_t, ·)`) is
`IsSubgradient Y (−F(x_t, ·)) y_t (−g_t)`, i.e. `y_t ∈ Y` and
`F(x_t, y') ≤ F(x_t, y_t) + ⟨g_t, y' − y_t⟩` for `y' ∈ Y`.  Only the (super)gradients at the played
points are assumed, not subdifferentiability everywhere.  The max and min of `F` are `sSup`/`sInf`
of images (both sets are bounded under these hypotheses, so these are the true sup and inf);
`R_{T,x}` is `weightedRegret X 1 f x T`, and the max in `R_{T,y}` is `sSup` of the image of `Y`
(attained: a linear function on a nonempty compact set). -/
theorem theorem_2_1_p2o_stage3 {n m : ℕ} (X : Set (E n)) (Y : Set (E m))
    (hXne : X.Nonempty) (hXc : IsCompact X) (hXcv : Convex ℝ X)
    (hYne : Y.Nonempty) (hYc : IsCompact Y) (hYcv : Convex ℝ Y)
    (F : E n → E m → ℝ)
    (hFx : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' => F x' y'))
    (hFy : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' => F x' y'))
    (x : ℕ → E n) (y : ℕ → E m) (f : ℕ → E n) (g : ℕ → E m) (T : ℕ) (hT : 1 ≤ T)
    (hf : ∀ t ∈ Finset.Icc 1 T,
      BubeckCO.PSGD.IsSubgradient X (fun x' => F x' (y t)) (x t) (f t))
    (hg : ∀ t ∈ Finset.Icc 1 T,
      BubeckCO.PSGD.IsSubgradient Y (fun y' => -F (x t) y') (y t) (-g t)) :
    sSup ((fun y' => F ((T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, x t) y') '' Y)
        - sInf ((fun x' => F x' ((T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, y t)) '' X) ≤
      (weightedRegret X (fun _ => 1) f x T
        + (sSup ((fun y' => ∑ t ∈ Finset.Icc 1 T, ⟪g t, y'⟫) '' Y)
            - ∑ t ∈ Finset.Icc 1 T, ⟪g t, y t⟫)) / T := by
              have hTpos : (0:ℝ) < T := by exact_mod_cast hT
              have hTne : (T:ℝ) ≠ 0 := hTpos.ne'
              have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
              have hw : ∑ _t ∈ Finset.Icc 1 T, (T:ℝ)⁻¹ = 1 := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hTne]
              set S : ℝ := ∑ t ∈ Finset.Icc 1 T, F (x t) (y t) with hS
              set Lf : E n → ℝ := fun x' => ∑ t ∈ Finset.Icc 1 T, ⟪f t, x'⟫ with hLf
              set Lg : E m → ℝ := fun y' => ∑ t ∈ Finset.Icc 1 T, ⟪g t, y'⟫ with hLg
              have hLfc : Continuous Lf := by
                simp only [hLf]; fun_prop
              have hLgc : Continuous Lg := by
                simp only [hLg]; fun_prop
              have hLfb : BddBelow (Lf '' X) := hXc.bddBelow_image hLfc.continuousOn
              have hLgb : BddAbove (Lg '' Y) := hYc.bddAbove_image hLgc.continuousOn
              have hxX : ∀ t ∈ Finset.Icc 1 T, x t ∈ X := fun t ht => (hf t ht).1
              have hyY : ∀ t ∈ Finset.Icc 1 T, y t ∈ Y := fun t ht => (hg t ht).1
              have hupper : ∀ y' ∈ Y, F ((T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, x t) y'
                  ≤ (T:ℝ)⁻¹ * (S + (Lg y' - ∑ t ∈ Finset.Icc 1 T, ⟪g t, y t⟫)) := by
                intro y' hy'
                have h1 := (hFx y' hy').map_sum_le (t := Finset.Icc 1 T) (w := fun _ => (T:ℝ)⁻¹)
                  (p := x) (fun _ _ => (inv_pos.mpr hTpos).le) hw hxX
                rw [← Finset.smul_sum (f := x)] at h1
                refine h1.trans ?_
                simp only [smul_eq_mul, hS, hLg]
                rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
                apply Finset.sum_le_sum
                intro t ht
                apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hTpos).le
                have := (hg t ht).2 y' hy'
                simp only [inner_neg_left, inner_sub_right] at this
                linarith
              have hlower : ∀ x' ∈ X, (T:ℝ)⁻¹ * (S - (∑ t ∈ Finset.Icc 1 T, ⟪f t, x t⟫ - Lf x'))
                  ≤ F x' ((T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, y t) := by
                intro x' hx'
                have h1 := (hFy x' hx').le_map_sum (t := Finset.Icc 1 T) (w := fun _ => (T:ℝ)⁻¹)
                  (p := y) (fun _ _ => (inv_pos.mpr hTpos).le) hw hyY
                rw [← Finset.smul_sum (f := y)] at h1
                refine le_trans ?_ h1
                simp only [smul_eq_mul, hS, hLf]
                rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
                apply Finset.sum_le_sum
                intro t ht
                apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hTpos).le
                have := (hf t ht).2 x' hx'
                simp only [inner_sub_right] at this
                linarith
              have hsup : sSup ((fun y' => F ((T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, x t) y') '' Y)
                  ≤ (T:ℝ)⁻¹ * (S + (sSup (Lg '' Y) - ∑ t ∈ Finset.Icc 1 T, ⟪g t, y t⟫)) := by
                apply csSup_le (hYne.image _)
                rintro _ ⟨y', hy', rfl⟩
                refine (hupper y' hy').trans ?_
                apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hTpos).le
                have := le_csSup hLgb ⟨y', hy', rfl⟩
                linarith
              have hinf : (T:ℝ)⁻¹ * (S - (∑ t ∈ Finset.Icc 1 T, ⟪f t, x t⟫ - sInf (Lf '' X)))
                  ≤ sInf ((fun x' => F x' ((T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, y t)) '' X) := by
                apply le_csInf (hXne.image _)
                rintro _ ⟨x', hx', rfl⟩
                refine le_trans ?_ (hlower x' hx')
                apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hTpos).le
                have := csInf_le hLfb ⟨x', hx', rfl⟩
                linarith
              have hR : weightedRegret X (fun _ => 1) f x T
                  = ∑ t ∈ Finset.Icc 1 T, ⟪f t, x t⟫ - sInf (Lf '' X) := by
                simp [weightedRegret, ApproachRegret.Calibration.linRegret, hLf]
              rw [hR, div_eq_inv_mul]
              have : sSup (Lg '' Y) = sSup ((fun y' => ∑ t ∈ Finset.Icc 1 T, ⟪g t, y'⟫) '' Y) := rfl
              rw [← this]
              nlinarith [hsup, hinf]

end ConicBlackwell.Supplement

theorem solution : type_of% @ConicBlackwell.Supplement.theorem_2_1_p2o_stage3 := @ConicBlackwell.Supplement.theorem_2_1_p2o_stage3
