-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_barrier_candidate_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:26:25.107673+00:00
-- url     : https://prove2.me/submissions/b1ab203c-abe9-4491-92ad-317f6bea8efc

import Theorems.hex_e1.hex_99.Thm_LoeffenRenaud2010_Bridges_barrier_clip_derivative
import Theorems.hex_8a.hex_44.Thm_LoeffenRenaud2010_Bridges_barrier_base_expansion_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Add

open MeasureTheory Set AvramDividend.Classical
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K b : ℝ) (hb : 0 ≤ b)
    (hC : ContinuousOn W (Ici 0)) (hN : ∀ t < 0, W t = 0)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t)
    (hP : ∀ t > 0, 0 < deriv W t)
    (hMax : ∀ t ≥ 0, LoeffenRenaud2010.F W q m S K t ≤ LoeffenRenaud2010.F W q m S K b) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    ∀ x > 0, ∃ d ≥ (1 : ℝ), HasDerivAt v d x := by
  let v := LoeffenRenaud2010.barrierValue W q m S K b
  let B := LoeffenRenaud2010.base W q m S K
  let A := LoeffenRenaud2010.A W q m S K
  let F := LoeffenRenaud2010.F W q m S K
  let g := fun t => B t+F b*W t
  change ∀ x > 0, ∃ d ≥ (1 : ℝ), HasDerivAt v d x
  intro x hx
  have hbD := (LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative W q m S K hC).2
  have hG (t : ℝ) (ht : 0 < t) : HasDerivAt g (A t+F b*deriv W t) t :=
    (hbD t ht).add ((hD t ht).hasDerivAt.const_mul _)
  have he (t : ℝ) (ht : 0 < t) : F t = (1-A t)/deriv W t := by
    simp [F,A,LoeffenRenaud2010.F,AvramDividend.Classical.scaleDeriv,ht.ne',AvramDividend.Classical.divE]
  have hV : v = fun t => if t ≤ b then g t else t-b+g b := by
    funext t
    by_cases hn : t < 0
    · have htb := hn.le.trans hb
      simp [v,LoeffenRenaud2010.barrierValue,hn,htb,g,B,LoeffenRenaud2010.base,hN t hn]
    · by_cases htb : t ≤ b
      · simp [v,LoeffenRenaud2010.barrierValue,hn,htb,g,B,F]
      · simp only [v,LoeffenRenaud2010.barrierValue,if_neg hn,if_neg htb,g,B,F]
        ring
  by_cases hb0 : b = 0
  · have H : HasDerivAt (fun t : ℝ => t-b+g b) 1 x :=
      ((hasDerivAt_id x).sub_const b).add_const (g b)
    refine ⟨1,le_rfl,?_⟩
    rw [hV]
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show b < x by rwa [hb0])] with t ht
    exact if_neg (not_le_of_gt (mem_Ioi.mp ht))
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hmult (t : ℝ) (ht : 0 < t) : F t*deriv W t = 1-A t := by
    rw [he t ht,div_mul_cancel₀ _ (hP t ht).ne']
  have htang : HasDerivAt g 1 b := by
    have H := hG b hbpos
    rw [hmult b hbpos,show A b+(1-A b)=1 by ring] at H
    exact H
  obtain ⟨hbelow,habove⟩ := LoeffenRenaud2010.Bridges.barrier_clip_derivative g b htang
    (fun t ht _ => (hG t ht).differentiableAt)
  rw [hV]
  by_cases hxb : x < b
  · have H := mul_le_mul_of_nonneg_right (hMax x hx.le) (hP x hx).le
    change F x*deriv W x ≤ F b*deriv W x at H
    rw [hmult x hx] at H
    refine ⟨A x+F b*deriv W x,by linarith,?_⟩
    have hd := hbelow x hx hxb
    rw [(hG x hx).deriv] at hd
    exact hd
  · exact ⟨1,le_rfl,habove x (le_of_not_gt hxb)⟩
