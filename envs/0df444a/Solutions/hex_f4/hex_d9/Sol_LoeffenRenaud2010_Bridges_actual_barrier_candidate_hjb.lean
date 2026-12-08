-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_barrier_candidate_hjb
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:25:28.053506+00:00
-- url     : https://prove2.me/submissions/4f44d9bd-37f1-48b5-ad67-171b8dc07d37

import Theorems.hex_df.hex_6d.Thm_LoeffenRenaud2010_Bridges_actual_barrier_candidate_derivatives
import Theorems.hex_d6.hex_28.Thm_LoeffenRenaud2010_Bridges_actual_barrier_above_hjb
import Theorems.hex_5c.hex_78.Thm_LoeffenRenaud2010_Bridges_actual_clipped_generator_below
import Theorems.hex_8a.hex_44.Thm_LoeffenRenaud2010_Bridges_barrier_base_expansion_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q m S K b : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hb : 0 ≤ b)
    (hC : ContinuousOn W (Ici 0)) (hN : ∀ t < 0, W t = 0)
    (hM : Monotone W) (hWb : 0 ≤ W b)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t)
    (hP : ∀ t > 0, 0 < deriv W t)
    (hBC : ContinuousOn (LoeffenRenaud2010.base W q m S K) (Ici 0))
    (hMax : ∀ t ≥ 0, LoeffenRenaud2010.F W q m S K t ≤ LoeffenRenaud2010.F W q m S K b)
    (hAnti : AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b)) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    let g := fun c t => LoeffenRenaud2010.base W q m S K t+LoeffenRenaud2010.F W q m S K c*W t
    (∀ x > 0, X.GeneratorIntegrable v x) →
    (∀ c x, 0 < x → X.GeneratorIntegrable (g c) x ∧ X.generator (g c) x-q*g c x=0) →
    (X.σ ≠ 0 → ∀ c x, 0 < x → DifferentiableAt ℝ (deriv (g c)) x) →
    ∀ x > 0, 1 ≤ deriv v x ∧ X.generator v x-q*v x ≤ 0 := by
  let v := LoeffenRenaud2010.barrierValue W q m S K b
  let B := LoeffenRenaud2010.base W q m S K
  let A := LoeffenRenaud2010.A W q m S K
  let F := LoeffenRenaud2010.F W q m S K
  let g := fun c t => B t+F c*W t
  change (∀ x > 0, X.GeneratorIntegrable v x) →
    (∀ c x, 0 < x → X.GeneratorIntegrable (g c) x ∧ X.generator (g c) x-q*g c x=0) →
    (X.σ ≠ 0 → ∀ c x, 0 < x → DifferentiableAt ℝ (deriv (g c)) x) →
    ∀ x > 0, 1 ≤ deriv v x ∧ X.generator v x-q*v x ≤ 0
  intro hv hg hg2 x hx
  obtain ⟨k,hk,hkv⟩ := LoeffenRenaud2010.Bridges.actual_barrier_candidate_derivatives
    W q m S K b hb hC hN hD hP hMax x hx
  refine ⟨hkv.deriv.symm ▸ hk,?_⟩
  by_cases hbx : b < x
  · exact LoeffenRenaud2010.Bridges.actual_barrier_above_hjb X q m S K b x hq W hb hbx
      hC hN hM hWb hD hP hBC (hMax x hx.le) hAnti
      (hv x hx) (hg x x hx).1 (hg x x hx).2 (fun h => hg2 h x x hx)
  have hxb := le_of_not_gt hbx
  have hbpos := hx.trans_le hxb
  have hV : v = fun t => if t ≤ b then g b t else t-b+g b b := by
    funext t
    by_cases hn : t < 0
    · have htb := hn.le.trans hb
      simp [v,LoeffenRenaud2010.barrierValue,hn,htb,g,B,LoeffenRenaud2010.base,hN t hn]
    · by_cases htb : t ≤ b
      · simp [v,LoeffenRenaud2010.barrierValue,hn,htb,g,B,F]
      · simp only [v,LoeffenRenaud2010.barrierValue,if_neg hn,if_neg htb,g,B,F]
        ring
  have hdg (t : ℝ) (ht : 0 < t) : HasDerivAt (g b) (A t+F b*deriv W t) t :=
    ((LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative W q m S K hC).2 t ht).add
      ((hD t ht).hasDerivAt.const_mul _)
  have he (t : ℝ) (ht : 0 < t) : F t*deriv W t=1-A t := by
    have H : F t=(1-A t)/deriv W t := by
      simp [F,A,LoeffenRenaud2010.F,AvramDividend.Classical.scaleDeriv,ht.ne',AvramDividend.Classical.divE]
    rw [H,div_mul_cancel₀ _ (hP t ht).ne']
  have htan : HasDerivAt (g b) 1 b := by
    have H := hdg b hbpos
    rw [he b hbpos,show A b+(1-A b)=1 by ring] at H
    exact H
  have hmin : ∀ᶠ t in 𝓝 b, 1 ≤ deriv (g b) t := by
    filter_upwards [Ioi_mem_nhds hbpos] with t ht
    have H := mul_le_mul_of_nonneg_right (hMax t ht.le) (hP t ht).le
    change F t*deriv W t ≤ F b*deriv W t at H
    rw [he t ht] at H
    rw [(hdg t ht).deriv]
    linarith
  have h := (LoeffenRenaud2010.Bridges.actual_clipped_generator_below X (g b) b hbpos htan
    (fun t ht _ => (hdg t ht).differentiableAt) (fun h => hg2 h b b hbpos) hmin
    x hx hxb (hg b x hx).1).2
  rw [← hV] at h
  have hval : v x=g b x := by simp only [hV,if_pos hxb]
  rw [h,hval,(hg b x hx).2]
