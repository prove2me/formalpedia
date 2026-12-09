-- Prove2me | solution 1 for Noba2021.Bridges.temporalCharacteristicComponents
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:12:09.682436+00:00
-- url     : https://prove2.me/submissions/6df259c8-394d-431c-9b39-faa4fb1a5bdf

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ Ψ : ℝ → ℂ, (∀ (t : ℝ≥0) ξ, charFun (P.map (M.X t)) ξ =
        Complex.exp ((↑(t:ℝ) : ℂ) * Ψ ξ)) ∧
      (∀ ξ, Integrable (fun z : ℝ => 1-Real.cos (ξ*z)) M.ν ∧
        - (Ψ ξ).re = (M.σ2 : ℝ) * ξ ^ 2 / 2 + ∫ z, (1-Real.cos (ξ*z)) ∂M.ν) ∧
      (∀ ξ, (Ψ ξ).im = M.γ*ξ + ∫ z, Real.sin (ξ*z) -
        (if |z| < 1 then ξ*z else 0) ∂M.ν) := by
  let f (ξ z : ℝ) : ℂ := Complex.exp (Complex.I * (↑(ξ*z) : ℂ)) - 1 -
    (if |z| < 1 then Complex.I * (↑(ξ*z) : ℂ) else 0)
  let Ψ (ξ : ℝ) : ℂ := Complex.I * (↑(M.γ*ξ) : ℂ) -
    Complex.ofReal ((M.σ2:ℝ)*ξ^2/2) + ∫ z, f ξ z ∂M.ν
  have hf (ξ : ℝ) : Integrable (f ξ) M.ν := M.triplet.2.2.1 ξ
  have he (ξ z : ℝ) : (f ξ z).re = Real.cos (ξ*z) - 1 := by
    by_cases hz : |z| < 1 <;> simp [f,hz,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hRe (ξ : ℝ) : (∫ z, f ξ z ∂M.ν).re = ∫ z, Real.cos (ξ*z)-1 ∂M.ν := by
    have hr := integral_re (hf ξ)
    change (∫ z, (f ξ z).re ∂M.ν) = (∫ z, f ξ z ∂M.ν).re at hr
    rw [← hr]
    exact integral_congr_ae (Eventually.of_forall (he ξ))
  have hI (ξ : ℝ) : Integrable (fun z : ℝ => 1-Real.cos (ξ*z)) M.ν := by
    have hh : Integrable (fun z => -(f ξ z).re) M.ν :=
      (Complex.reCLM.integrable_comp (hf ξ)).neg
    exact hh.congr (Eventually.of_forall (fun z => by change -(f ξ z).re = 1 - Real.cos (ξ*z); rw [he]; ring))
  have hψ (ξ : ℝ) : -(Ψ ξ).re =
      (M.σ2 : ℝ)*ξ^2/2 + ∫ z, (1-Real.cos (ξ*z)) ∂M.ν := by
    simp only [Ψ,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_sub,hRe]
    have hn : (fun z : ℝ => 1-Real.cos (ξ*z)) = fun z => -(Real.cos (ξ*z)-1) :=
      funext fun _ => by ring
    rw [hn,integral_neg]
    ring
  have hIm (ξ : ℝ) :
      (Ψ ξ).im = M.γ*ξ + ∫ z, Real.sin (ξ*z) - (if |z| < 1 then ξ*z else 0) ∂M.ν := by
    have hh := integral_im (hf ξ)
    change (∫ z, (f ξ z).im ∂M.ν) = (∫ z, f ξ z ∂M.ν).im at hh
    simp only [Ψ,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add,sub_zero]
    rw [← hh]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : |z| < 1 <;> simp [f,hz,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  refine ⟨Ψ,?_,fun ξ => ⟨hI ξ,hψ ξ⟩,hIm⟩
  intro t ξ
  have ht : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  have hf' : Measurable (fun z : ℝ => Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)) := by fun_prop
  rw [charFun_apply_real,integral_map ht.aemeasurable hf'.aestronglyMeasurable]
  have hE (z : ℝ) : (ξ:ℂ)*(z:ℂ)*Complex.I = Complex.I * (↑(ξ*z) : ℂ) := by
    push_cast; ring
  simp_rw [hE]
  simpa [f,Ψ] using M.triplet.2.2.2 t ξ
