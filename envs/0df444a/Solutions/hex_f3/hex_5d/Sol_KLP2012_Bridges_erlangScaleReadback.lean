-- Prove2me | solution 1 for KLP2012.Bridges.erlangScaleReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:46:52.86748+00:00
-- url     : https://prove2.me/submissions/84af20c7-c39e-40be-aa19-f8a9821cb1ee

import Mathlib
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_4b.hex_f9.Thm_KLP2012_Bridges_erlangPartialFraction
open MeasureTheory Set Filter AvramDividend.Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

theorem solution (c a b p β : ℝ) (hc : c≠0)
    (hab : a<b) (hap : b<p) (hp0 : 0<p) (hpβ : p≤β)
    (ha : (c*a-101/10)*(1+a)^2+10=0)
    (hb : (c*b-101/10)*(1+b)^2+10=0)
    (hp : (c*p-101/10)*(1+p)^2+10=0)
    (W : ℝ → ℝ) (hW : ContinuousOn W (Ioi 0))
    (hL : ∀ θ>β,
      IntegrableOn (fun y=>Real.exp (-θ*y)*W y) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ),Real.exp (-θ*y)*W y) =
        (c*θ-10*(1-((1+θ)⁻¹)^2)-1/10)⁻¹) :
    let A := (1+a)^2/(c*(a-b)*(a-p))
    let B := (1+b)^2/(c*(b-a)*(b-p))
    let C := (1+p)^2/(c*(p-a)*(p-b))
    ∀ x>0,W x=A*Real.exp (a*x)+B*Real.exp (b*x)+C*Real.exp (p*x) := by
  intro A B C
  let F (y : ℝ) := A*Real.exp (a*y)+B*Real.exp (b*y)+C*Real.exp (p*y)
  have hF : Continuous F := by dsimp [F]; fun_prop
  apply continuousOn_Ioi_eq_of_laplace_eq_signed W F β hW hF.continuousOn
  intro θ hθ
  have ht := (hpβ.trans_lt hθ)
  have hneg (t : ℝ) (h : t<θ) : t-θ<0 := sub_neg.mpr h
  have hI (t : ℝ) (h : t<θ) : IntegrableOn (fun y=>Real.exp ((t-θ)*y)) (Ioi (0:ℝ)) :=
    integrableOn_exp_mul_Ioi (hneg t h) 0
  have hxA := hab.trans (hap.trans ht)
  have hxB := hap.trans ht
  have hExp (y : ℝ) : Real.exp (-θ*y)*F y =
      A*Real.exp ((a-θ)*y)+B*Real.exp ((b-θ)*y)+C*Real.exp ((p-θ)*y) := by
    have help (r : ℝ) : Real.exp (-θ*y)*Real.exp (r*y)=Real.exp ((r-θ)*y) := by
      rw [←Real.exp_add]; congr 1; ring
    dsimp only [F]
    rw [mul_add,mul_add,mul_left_comm _ A,help,mul_left_comm _ B,help,mul_left_comm _ C,help]
  have hAA := (hI a hxA).const_mul A
  have hBB := (hI b hxB).const_mul B
  have hCC := (hI p ht).const_mul C
  refine ⟨by simpa only [neg_mul] using (hL θ hθ).1,?_,?_⟩
  · simp_rw [hExp]
    exact (hAA.add hBB).add hCC
  · simp_rw [hExp]
    have hAB : IntegrableOn (fun y => A*Real.exp ((a-θ)*y)+B*Real.exp ((b-θ)*y)) (Ioi (0:ℝ)) := hAA.add hBB
    rw [(hL θ hθ).2,integral_add hAB hCC,integral_add hAA hBB,
      integral_const_mul,integral_const_mul,integral_const_mul,
      integral_exp_mul_Ioi (hneg a hxA),integral_exp_mul_Ioi (hneg b hxB),integral_exp_mul_Ioi (hneg p ht)]
    have h := KLP2012.Bridges.erlangPartialFraction c a b p θ hc hab.ne (hab.trans hap).ne hap.ne
      ha hb hp hxA.ne' hxB.ne' ht.ne' (by linarith [hp0.trans ht])
    have hh := h.symm
    rw [hh]
    simp only [mul_zero,Real.exp_zero]
    dsimp only [A,B,C]
    field_simp [hxA.ne',hxB.ne',ht.ne',ne_of_lt (hneg a hxA),ne_of_lt (hneg b hxB),ne_of_lt (hneg p ht)]
    ring
