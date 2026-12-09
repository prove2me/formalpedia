-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.parisianVolterraAtHigherRate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:03.356651+00:00
-- url     : https://prove2.me/submissions/03f1b5e4-caba-45d4-bd0d-2e151b76b373

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_54.hex_73.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_product
import Theorems.hex_90.hex_60.Thm_AvramDividend_Classical_positive_causal_convolution_continuous_of_weighted_integrable
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (hp : 0 < p)
    (W W' : ℝ → ℝ) (hW : IsScaleFunction L q W) (hW' : IsScaleFunction L (p+q) W')
    (hθ : 0 ≤ phi L (p+q)) (hroot : L.ψ (phi L (p+q)) = p+q)
    (hdom : ∀ s > phi L (p+q), p+q < L.ψ s)
    (hZc : ContinuousOn (parisianScale L p q W) (Ici 0)) :
    ∀ x ≥ 0, parisianScale L p q W x +
      p*(∫ y in Ioc (0 : ℝ) x, W' y * parisianScale L p q W (x-y))
        = Real.exp (phi L (p+q)*x) := by
  let θ := phi L (p+q)
  let Z := parisianScale L p q W
  let E (x : ℝ) := Real.exp (θ*x)
  let C (f g : ℝ → ℝ) (x : ℝ) := ∫ y in Ioc (0 : ℝ) x, f y*g (x-y)
  let F (x : ℝ) := Z x+p*C W' Z x
  have he (x : ℝ) (hx : 0 ≤ x) : Z x = E x-p*C W E x := by
    unfold Z parisianScale secondScale
    rw [if_pos hx, AvramDividend.Penalty2015.exponentialScale, if_neg (not_lt_of_ge hx),
      intervalIntegral.integral_of_le hx, hroot]
    have hh : q-(p+q) = -p := by ring
    rw [hh]
    have hCE : (∫ y in Ioc (0 : ℝ) x, Real.exp (phi L (p+q)*(x-y))*W y) = C W E x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y _
      dsimp [E, θ]
      ring
    rw [hCE]
    dsimp [E, θ]
    ring
  let D (s : ℝ) (f : ℝ → ℝ) (y : ℝ) := Real.exp (-(s*y))*f y
  let A (s : ℝ) (f : ℝ → ℝ) := ∫ y in Ioi (0 : ℝ), D s f y
  have hdata (s : ℝ) (hs : θ<s) :
      IntegrableOn (D s W) (Ioi 0) ∧ A s W = (L.ψ s-q)⁻¹ ∧
      IntegrableOn (D s W') (Ioi 0) ∧ A s W' = (L.ψ s-(p+q))⁻¹ ∧
      IntegrableOn (D s E) (Ioi 0) ∧ A s E = (s-θ)⁻¹ := by
    have hs0 : 0 ≤ s := hθ.trans hs.le
    have hψ := hdom s hs
    have hq : q < L.ψ s := by linarith
    have ⟨hi,hj⟩ := hW.2.2.2.2 s hs0 hq
    have ⟨hi',hj'⟩ := hW'.2.2.2.2 s hs0 hψ
    have hDE : D s E = fun y => Real.exp ((θ-s)*y) := by
      funext y
      dsimp [D,E]
      rw [← Real.exp_add]
      congr 1
      ring
    refine ⟨hi,hj,hi',hj',?_,?_⟩
    · rw [hDE]; exact integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0
    · unfold A
      rw [hDE, integral_exp_mul_Ioi (sub_neg.mpr hs)]
      rw [show θ-s= -(s-θ) by ring, div_neg]
      simp [div_eq_mul_inv]
  have hZlap (s : ℝ) (hs : θ<s) : IntegrableOn (D s Z) (Ioi 0) ∧
      A s Z = A s E-p*(A s W*A s E) := by
    obtain ⟨hWi,_,_,_,hEi,_⟩ := hdata s hs
    have hci : IntegrableOn (D s (C W E)) (Ioi 0) :=
      positive_causal_convolution_laplace_integrable W E s hWi hEi
    have hprop (y : ℝ) (hy : y ∈ Ioi 0) :
        D s Z y = D s E y-p*D s (C W E) y := by
      dsimp [D]
      rw [he y hy.le]
      ring
    refine ⟨(integrableOn_congr_fun hprop measurableSet_Ioi).2
      (hEi.sub (hci.const_mul p)), ?_⟩
    unfold A
    rw [setIntegral_congr_fun measurableSet_Ioi hprop,
      integral_sub hEi (hci.const_mul p), integral_const_mul]
    rw [show (∫ y in Ioi (0 : ℝ), D s (C W E) y) = _ from
      positive_causal_convolution_laplace_product W E s hWi hEi]
  have hFi (s : ℝ) (hs : θ<s) : IntegrableOn (D s F) (Ioi 0) ∧ A s F = A s E := by
    obtain ⟨hWi,hWa,hW'i,hW'a,hEi,hEa⟩ := hdata s hs
    obtain ⟨hZi,hZa⟩ := hZlap s hs
    have hci : IntegrableOn (D s (C W' Z)) (Ioi 0) :=
      positive_causal_convolution_laplace_integrable W' Z s hW'i hZi
    have hEq : D s F = fun y => D s Z y+p*D s (C W' Z) y := by
      funext y; dsimp [D,F]; ring
    refine ⟨by rw [hEq]; exact hZi.add (hci.const_mul p), ?_⟩
    have hAF : A s F = A s Z+p*(A s W'*A s Z) := by
      unfold A
      rw [hEq, integral_add hZi (hci.const_mul p), integral_const_mul]
      rw [show (∫ y in Ioi (0 : ℝ), D s (C W' Z) y) = _ from
        positive_causal_convolution_laplace_product W' Z s hW'i hZi]
    rw [hAF,hZa,hWa,hW'a]
    have hψ := hdom s hs
    have hn : L.ψ s-q ≠ 0 := ne_of_gt (by linarith)
    have hn' : L.ψ s-(p+q) ≠ 0 := ne_of_gt (by linarith)
    field_simp [hn,hn']
    <;> ring
  have hC : ContinuousOn (C W' Z) (Ioi 0) :=
    positive_causal_convolution_continuous_of_weighted_integrable W' Z (θ+1)
      hW'.2.2.1 (hZlap (θ+1) (by linarith)).1
  have hF : ContinuousOn F (Ioi 0) :=
    (hZc.mono Ioi_subset_Ici_self).add (continuousOn_const.mul hC)
  have he' : ContinuousOn E (Ioi 0) := by unfold E; fun_prop
  have hpos : ∀ x > 0, F x = E x :=
    continuousOn_Ioi_eq_of_laplace_eq_signed F E θ hF he'
      (fun s hs => by
        simpa [D, A, neg_mul] using
          (show IntegrableOn (D s F) (Ioi 0) ∧ IntegrableOn (D s E) (Ioi 0) ∧
            A s F = A s E from ⟨(hFi s hs).1,(hdata s hs).2.2.2.2.1,(hFi s hs).2⟩))
  intro x hx
  rcases eq_or_lt_of_le hx with hzero | hx'
  · subst x
    have h0 := he 0 le_rfl
    simp [C] at h0
    simpa [C,F,Z,E] using h0
  · exact hpos x hx'
