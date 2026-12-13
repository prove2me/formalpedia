-- Prove2me | solution 1 for RefractedLevy2010.Bridges.profitableDownDensityLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:52:28.793188+00:00
-- url     : https://prove2.me/submissions/d909eabe-7b9d-4985-8ada-82a55703e585

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_34.hex_c3.Thm_RefractedLevy2010_Bridges_smallRootTailLimits
import Theorems.hex_26.hex_e2.Thm_RefractedLevy2010_Bridges_rootTailAlgebra
import Theorems.hex_87.hex_e5.Thm_RefractedLevy2010_Bridges_rootShiftedTailAlgebra
import Theorems.hex_46.hex_a6.Thm_RefractedLevy2010_Bridges_refractedKernelNonnegative
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b)
    (qn rn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n) (hr : ∀ n, 0 < rn n)
    (hr0 : Tendsto rn atTop (𝓝 0)) (hEq : ∀ n, X.ψ (rn n)-qn n = δ*rn n)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n))
    (hWpt : ∀ y, Tendsto (fun n => Wn n y) atTop (𝓝 (W y)))
    (hw : Tendsto (fun n => w (Wn n) (Vn n) δ b x 0) atTop (𝓝 (w W V δ b x 0)))
    (hk : ∀ y, Tendsto (fun n => kernel (Wn n) (Vn n) δ b x y) atTop (𝓝 (kernel W V δ b x y)))
    (hDen : 0 < δ⁻¹-W b) :
    let d (y : ℝ) := if 0 ≤ y then
      w W V δ b x 0/(δ⁻¹-W b)*(if b ≤ y then δ⁻¹ else δ⁻¹-W (b-y)) -
        kernel W V δ b x y else 0
    (∀ y, Tendsto (fun n => downDensity (Wn n) (Vn n) δ b (rn n) x y) atTop (𝓝 (d y))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y, downDensity (Wn n) (Vn n) δ b (rn n) x y ≤ C) := by
  intro d
  have hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hT (t : ℝ) (ht : 0 ≤ t) :=
    (Bridges.smallRootTailLimits X hX δ hδ.1 qn rn hqn hr hr0 hEq W Wn hWn hWpt t ht).2
  let R (n : ℕ) := w (Wn n) (Vn n) δ b x 0/tailLaplace (deriv (Wn n)) (rn n) b
  let R₀ := w W V δ b x 0/(δ⁻¹-W b)
  have hR : Tendsto R atTop (𝓝 R₀) := hw.div (hT b hb) hDen.ne'
  let c (n : ℕ) (y : ℝ) := if b ≤ y then Real.exp (-rn n*y)/δ else
    tailLaplace (fun z => deriv (Wn n) (z-y)) (rn n) b
  have hE (y : ℝ) : Tendsto (fun n => Real.exp (-rn n*y)) atTop (𝓝 1) := by
    simpa only [neg_zero,zero_mul,Real.exp_zero] using (hr0.neg.mul_const y).rexp
  have hC (y : ℝ) : Tendsto (fun n => c n y) atTop (𝓝 (if b ≤ y then δ⁻¹ else δ⁻¹-W (b-y))) := by
    by_cases hy : b ≤ y
    · simpa only [c,if_pos hy,one_div] using (hE y).div_const δ
    · have hc := sub_nonneg.mpr (le_of_not_ge hy)
      have H := (hE y).mul (hT (b-y) hc)
      simp only [one_mul] at H
      have he (n : ℕ) : Real.exp (-rn n*y)*tailLaplace (deriv (Wn n)) (rn n) (b-y) = c n y := by
        dsimp only [c]
        rw [if_neg hy,Bridges.rootShiftedTailAlgebra X hX δ (qn n) (rn n) b y hδ.1 (hqn n)
          (hr n) (le_of_not_ge hy) (hEq n) (Wn n) (hWn n)]
      simpa only [if_neg hy] using H.congr he
  constructor
  · intro y
    by_cases hy : 0 ≤ y
    · simpa only [downDensity,d,if_pos hy,R,R₀,c] using ((hR.mul (hC y)).sub (hk y))
    · simp [downDensity,d,hy]
  · let A := |R₀|+1
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine ⟨A/δ,div_nonneg hA hδ.1.le,?_⟩
    filter_upwards [(tendsto_order.mp hR.abs).2 A (by dsimp [A]; linarith)] with n hn
    obtain ⟨hWm,hWmon,hWnn⟩ := Bridges.classicalScaleGlobalShape (Wn n)
      (hWn n).1 (hWn n).2.1 (hWn n).2.2.1 (hWn n).2.2.2.1
    obtain ⟨_,_,hVnn⟩ := Bridges.classicalScaleGlobalShape (Vn n)
      (hVn n).1 (hVn n).2.1 (hVn n).2.2.1 (hVn n).2.2.2.1
    intro y
    by_cases hy : 0 ≤ y
    · have hcB : 0 ≤ c n y ∧ c n y ≤ δ⁻¹ := by
        have hh : Real.exp (-rn n*y) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr n).le) hy)
        by_cases hyb : b ≤ y
        · dsimp only [c]
          rw [if_pos hyb]
          exact ⟨div_nonneg (Real.exp_pos _).le hδ.1.le,
            (div_le_div_of_nonneg_right hh hδ.1.le).trans_eq (one_div _ )⟩
        · have hc := sub_nonneg.mpr (le_of_not_ge hyb)
          have hTail := (Bridges.rootTailAlgebra X hX δ (qn n) (rn n) (b-y) hδ.1 (hqn n)
            (hr n) hc (hEq n) (Wn n) (hWn n)).2
          have hN : 0 ≤ tailLaplace (deriv (Wn n)) (rn n) (b-y) := integral_nonneg (fun _ =>
            mul_nonneg (Real.exp_pos _).le hWmon.deriv_nonneg)
          have hB : tailLaplace (deriv (Wn n)) (rn n) (b-y) ≤ δ⁻¹ := by
            rw [hTail]
            exact (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (hWnn _))).trans
              (sub_le_self _ (mul_nonneg (hr n).le (intervalIntegral.integral_nonneg hc
                (fun _ _ => mul_nonneg (Real.exp_pos _).le (hWnn _)))))
          dsimp only [c]
          rw [if_neg hyb,Bridges.rootShiftedTailAlgebra X hX δ (qn n) (rn n) b y hδ.1 (hqn n)
            (hr n) (le_of_not_ge hyb) (hEq n) (Wn n) (hWn n)]
          exact ⟨mul_nonneg (Real.exp_pos _).le hN,(mul_le_of_le_one_left hN hh).trans hB⟩
      have hk0 := Bridges.refractedKernelNonnegative (Wn n) (Vn n) δ b x y hδ.1.le hWmon hWnn
        hVnn (hVn n).1
      change (if 0 ≤ y then R n*c n y-kernel (Wn n) (Vn n) δ b x y else 0) ≤ A/δ
      rw [if_pos hy,div_eq_mul_inv]
      exact (sub_le_self _ hk0).trans (mul_le_mul ((le_abs_self (R n)).trans hn.le) hcB.2 hcB.1 hA)
    · rw [downDensity,if_neg hy]
      exact div_nonneg hA hδ.1.le
