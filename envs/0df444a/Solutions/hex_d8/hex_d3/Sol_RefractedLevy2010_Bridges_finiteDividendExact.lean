-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteDividendExact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:48:11.30643+00:00
-- url     : https://prove2.me/submissions/28b8ff0b-1c74-4043-a3d4-6deb907284b5

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_6f.hex_13.Thm_RefractedLevy2010_Bridges_finiteScaleIntegral
import Theorems.hex_fe.hex_89.Thm_RefractedLevy2010_Bridges_refractedFiniteExponentialConvolution
import Theorems.hex_98.hex_45.Thm_RefractedLevy2010_Bridges_finiteDividendCancellation

open MeasureTheory Set RefractedLevy2010
open scoped BigOperators
noncomputable section

theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D θ : ι → ℝ) (E ρ : κ → ℝ) (δ q r b x F : ℝ)
    (hδ : 0 < δ) (hq : 0 < q) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hDiff : ∀ i j,θ i ≠ ρ j) (hρ : ∀ j,ρ j≠0)
    (W V : ℝ → ℝ) (hW : ∀ t ≥ 0,W t=∑ i,D i*Real.exp (θ i*t))
    (hV : ∀ t ≥ 0,V t=∑ j,E j*Real.exp (ρ j*t))
    (hV0 : ∀ t < 0,V t=0)
    (hF : F = r*Real.exp (r*b)*tailLaplace (deriv W) r b)
    (hRoot : ∀ i,δ*θ i*(∑ j,E j/(ρ j-θ i))=1)
    (hZero : ∑ j,E j/ρ j = 1/q) :
    dividendFormula W V q δ b r x =
    if x ≤ b then (∑ i,D i*Real.exp (θ i*x))/F else
      δ/q+δ*∑ j,((∑ i,E j/(ρ j-θ i)*D i*θ i*Real.exp (θ i*b))/F-E j/ρ j)*
        Real.exp (ρ j*(x-b)) := by
  unfold dividendFormula
  rw [← hF]
  by_cases hxb : x ≤ b
  · have hZ : ∫ t in (0:ℝ)..(x-b),V t=0 := by
      rw [intervalIntegral.integral_symm,neg_eq_zero,intervalIntegral.integral_of_le (sub_nonpos.mpr hxb)]
      have hE : V =ᵐ[volume.restrict (Ioc (x-b) 0)] 0 := by
        have hs : ∀ᵐ t ∂(volume.restrict (Ioc (x-b) 0)), t∈Ioc (x-b) 0 :=
          ae_restrict_mem measurableSet_Ioc
        have ht : ∀ᵐ t ∂(volume.restrict (Ioc (x-b) 0)), t ≠ (0:ℝ) :=
          ae_iff.mpr (by simpa using (measure_singleton (0:ℝ) : volume.restrict (Ioc (x-b) 0) {0}=0))
        filter_upwards [hs,ht] with t hs ht
        exact hV0 _ (hs.2.lt_of_ne ht)
      rw [integral_congr_ae hE]
      simp
    have hw : w W V δ b x 0=W x := by
      unfold w
      rw [sub_zero,intervalIntegral.integral_symm,intervalIntegral.integral_of_le hxb]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)]
      · simp
      · intro t ht
        dsimp only
        rw [hV0 _ (sub_neg.mpr ht.1),zero_mul]
    simp [if_pos hxb,Z,hZ,hw,hW x hx]
  · have hb' := le_of_lt (lt_of_not_ge hxb)
    rw [if_neg hxb]
    have hWI := Bridges.refractedFiniteExponentialConvolution D θ E ρ W V hW hV hDiff b x hb hb'
    have hInt := Bridges.finiteScaleIntegral E ρ V hV hρ (x-b) (sub_nonneg.mpr hb')
    simp only [Z,w,sub_zero,hWI,hW x hx,hInt]
    have hqE (s : ℝ) : δ/q*(1-(1+q*s)) = - (δ*s) := by field_simp; ring
    rw [hqE]
    rw [add_comm,← sub_eq_add_neg]
    exact Bridges.finiteDividendCancellation D θ E ρ δ q F b x hδ.ne' hDiff hRoot hZero
