-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_barrier_above_dominance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:49:44.762523+00:00
-- url     : https://prove2.me/submissions/a940df79-a8c5-410a-be78-606a83316415

import Theorems.hex_23.hex_3c.Thm_LoeffenRenaud2010_Bridges_barrier_dominance_from_slopes
import Theorems.hex_8a.hex_44.Thm_LoeffenRenaud2010_Bridges_barrier_base_expansion_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K b x : ℝ)
    (hb : 0 ≤ b) (hbx : b < x)
    (hC : ContinuousOn W (Ici 0)) (hN : ∀ t < 0, W t = 0)
    (hM : Monotone W) (hWb : 0 ≤ W b)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t)
    (hP : ∀ t > 0, 0 < deriv W t)
    (hBC : ContinuousOn (LoeffenRenaud2010.base W q m S K) (Ici 0))
    (hMax : LoeffenRenaud2010.F W q m S K x ≤ LoeffenRenaud2010.F W q m S K b)
    (hAnti : AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b)) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    let g := fun t => LoeffenRenaud2010.base W q m S K t+LoeffenRenaud2010.F W q m S K x*W t
    g x ≤ v x ∧ ∀ t ≤ x, v t-g t ≤ v x-g x := by
  let v := LoeffenRenaud2010.barrierValue W q m S K b
  let B := LoeffenRenaud2010.base W q m S K
  let A := LoeffenRenaud2010.A W q m S K
  let F := LoeffenRenaud2010.F W q m S K
  let g := fun t => B t+F x*W t
  let d := fun t => v t-g t
  let l := fun t => t-b+B b+F b*W b
  have ha : 0 ≤ F b-F x := sub_nonneg.mpr hMax
  have hDN (t : ℝ) (ht : t < 0) : d t = 0 := by
    simp [d,v,g,B,LoeffenRenaud2010.barrierValue,LoeffenRenaud2010.base,ht,hN t ht]
  have hDL (t : ℝ) (ht : t ∈ Icc 0 b) : d t=(F b-F x)*W t := by
    simp only [d,v,LoeffenRenaud2010.barrierValue,if_neg (not_lt_of_ge ht.1),if_pos ht.2,g,B,F]
    ring
  have hvl (t : ℝ) (ht : b ≤ t) : v t=l t := by
    have ht0 := hb.trans ht
    rcases eq_or_lt_of_le ht with he|hl
    · subst t
      simp [v,l,B,F,LoeffenRenaud2010.barrierValue,not_lt_of_ge hb]
    · simp [v,l,B,F,LoeffenRenaud2010.barrierValue,not_lt_of_ge ht0,not_le_of_gt hl]
  have hc : ContinuousOn d (Icc b x) := by
    have hg : ContinuousOn g (Ici 0) := hBC.add (continuous_const.continuousOn.mul hC)
    have hsub : Icc b x ⊆ Ici (0 : ℝ) := fun _ h => hb.trans h.1
    have hL : Continuous l := by dsimp [l]; fun_prop
    exact (hL.continuousOn.sub (hg.mono hsub)).congr (fun t ht => by simp [d,hvl t ht.1])
  have hr (t : ℝ) (ht : 0 < t) : F t*deriv W t=1-A t := by
    have H : F t = (1-A t)/deriv W t := by
      simp [F,A,LoeffenRenaud2010.F,AvramDividend.Classical.scaleDeriv,ht.ne',AvramDividend.Classical.divE]
    rw [H,div_mul_cancel₀ _ (hP t ht).ne']
  have hs (t : ℝ) (ht : t ∈ Ioo b x) : ∃ s : ℝ, 0 ≤ s ∧ HasDerivAt d s t := by
    have ht0 := hb.trans_lt ht.1
    have hgt : HasDerivAt g (A t+F x*deriv W t) t :=
      ((LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative W q m S K hC).2 t ht0).add
        ((hD t ht0).hasDerivAt.const_mul _)
    have hv : HasDerivAt v 1 t := by
      have H : HasDerivAt l 1 t :=
        (((hasDerivAt_id t).sub_const b).add_const (B b)).add_const (F b*W b)
      apply H.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht.1] with u hu
      exact hvl u (mem_Ioi.mp hu).le
    have HM := mul_le_mul_of_nonneg_right (hAnti ht.1 (ht.1.trans ht.2) ht.2.le) (hP t ht0).le
    change F x*deriv W t ≤ F t*deriv W t at HM
    rw [hr t ht0] at HM
    exact ⟨1-(A t+F x*deriv W t),by linarith,hv.sub hgt⟩
  have H := LoeffenRenaud2010.Bridges.barrier_dominance_from_slopes d W b x (F b-F x)
    hb hbx ha hM hWb hDN hDL hc hs
  exact ⟨sub_nonneg.mp H.1,H.2⟩
