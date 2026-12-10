-- Prove2me | solution 1 for Mata2024.Bridges.candidateDerivBorelProfile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:16:38.009796+00:00
-- url     : https://prove2.me/submissions/3a8d32b4-9b4d-482e-bef5-4191528c6405

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_0a.hex_5c.Thm_Mata2024_Bridges_densityExtendConstantAfterBarrier
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f d e : ℝ→ℝ) (b : ℝ) (hb : 0 < b)
    (h₁ : Cline1 f d) (h₂ : Cline2 f d e) (hEx : ∀ x>b,HasDerivAt f 1 x) :
    ∃ E : ℝ→ℝ, Measurable (deriv f) ∧ Cline2 f (deriv f) E ∧
      (∀ x>b, deriv f x=1 ∧ E x=0) := by
  let D := deriv f
  have hd (x : ℝ) (hx : 0<x) : D x=d x := (h₁.2.2.1 x hx).deriv
  have hC : ContinuousOn D (Ioi 0) := h₁.2.1.congr (fun x hx => hd x hx)
  have hDer (x : ℝ) (hx : 0<x) : HasDerivAt f (D x) x := hd x hx ▸ h₁.2.2.1 x hx
  have hC1 : Cline1 f D := ⟨h₁.1,hC,hDer,h₁.2.2.2⟩
  have hD (x : ℝ) (hx : b<x) : D x=1 := (hEx x hx).deriv
  have hDb : D b=1 := by
    have H := (hC b hb).continuousAt (Ioi_mem_nhds hb)
    have hF : D =ᶠ[𝓝[>] b] (fun _ => 1) := by
      filter_upwards [self_mem_nhdsWithin (a:=b) (s:=Ioi b)] with x hx using hD x hx
    exact tendsto_nhds_unique ((H.tendsto.mono_left nhdsWithin_le_nhds).congr' hF) tendsto_const_nhds
  have hConst (x : ℝ) (hx : b≤x) : D x=D b := by
    rcases hx.eq_or_lt with he|hl
    · rw [he]
    · rw [hD x hl,hDb]
  have hDen : DensityOn D e (Ioc 0 b) := by
    obtain ⟨hm,hBound,hI⟩ := h₂.2.2.2.1
    refine ⟨hm,?_,?_⟩
    · intro x hx
      obtain ⟨ε,C,hε,hB⟩ := hBound x hx.1
      exact ⟨ε,C,hε,fun y hy => hB y ⟨hy.1.1,hy.2⟩⟩
    · intro x hx y hy hxy
      obtain ⟨hi,he⟩ := hI x hx.1 y hy.1 hxy
      refine ⟨hi,?_⟩
      rw [hd x hx.1,hd y hy.1]
      exact he
  have hData : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) b), ContinuousWithinAt e (Ioc 0 b) x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have H := (ae_restrict_iff' measurableSet_Ioi).mp h₂.2.2.2.2
    filter_upwards [H] with x hx hxb
    exact (hx hxb.1).mono (fun _ hy => hy.1)
  obtain ⟨E,hE,hEC,hEe⟩ := Mata2024.Bridges.densityExtendConstantAfterBarrier D e b hb hDen hData hConst
  exact ⟨E,measurable_deriv f,⟨hC1,hC,hDer,hE,hEC⟩,fun x hx => ⟨hD x hx,hEe x hx⟩⟩
