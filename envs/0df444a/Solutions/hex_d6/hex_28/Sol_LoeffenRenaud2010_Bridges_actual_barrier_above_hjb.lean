-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_barrier_above_hjb
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:27:29.403111+00:00
-- url     : https://prove2.me/submissions/956c2865-f17c-45ee-8676-533ca0bb6e5a

import Theorems.hex_df.hex_35.Thm_LoeffenRenaud2010_Bridges_actual_barrier_above_dominance
import Theorems.hex_8a.hex_44.Thm_LoeffenRenaud2010_Bridges_barrier_base_expansion_derivative
import Theorems.hex_a8.hex_fa.Thm_LoeffenRenaud2010_Bridges_barrier_touch_left_curvature
import Theorems.hex_b2.hex_c5.Thm_LoeffenRenaud2010_Bridges_barrier_tangent_generator_comparison
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q m S K b x : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hb : 0 ≤ b) (hbx : b < x)
    (hC : ContinuousOn W (Ici 0)) (hN : ∀ t < 0, W t = 0)
    (hM : Monotone W) (hWb : 0 ≤ W b)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t)
    (hP : ∀ t > 0, 0 < deriv W t)
    (hBC : ContinuousOn (LoeffenRenaud2010.base W q m S K) (Ici 0))
    (hMax : LoeffenRenaud2010.F W q m S K x ≤ LoeffenRenaud2010.F W q m S K b)
    (hAnti : AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b)) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    let g := fun t => LoeffenRenaud2010.base W q m S K t+LoeffenRenaud2010.F W q m S K x*W t
    X.GeneratorIntegrable v x → X.GeneratorIntegrable g x →
    X.generator g x-q*g x=0 →
    (X.σ ≠ 0 → DifferentiableAt ℝ (deriv g) x) →
    X.generator v x-q*v x ≤ 0 := by
  let v := LoeffenRenaud2010.barrierValue W q m S K b
  let B := LoeffenRenaud2010.base W q m S K
  let A := LoeffenRenaud2010.A W q m S K
  let F := LoeffenRenaud2010.F W q m S K
  let g := fun t => B t+F x*W t
  change X.GeneratorIntegrable v x → X.GeneratorIntegrable g x →
    X.generator g x-q*g x=0 → (X.σ ≠ 0 → DifferentiableAt ℝ (deriv g) x) →
    X.generator v x-q*v x ≤ 0
  intro hvI hgI hgRes hg2
  have hx : 0 < x := hb.trans_lt hbx
  have hcmp := LoeffenRenaud2010.Bridges.actual_barrier_above_dominance W q m S K b x hb hbx
    hC hN hM hWb hD hP hBC hMax hAnti
  have hG (t : ℝ) (ht : 0 < t) : HasDerivAt g (A t+F x*deriv W t) t :=
    ((LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative W q m S K hC).2 t ht).add
      ((hD t ht).hasDerivAt.const_mul _)
  have he (t : ℝ) (ht : 0 < t) : F t*deriv W t=1-A t := by
    have H : F t=(1-A t)/deriv W t := by
      simp [F,A,LoeffenRenaud2010.F,AvramDividend.Classical.scaleDeriv,ht.ne',AvramDividend.Classical.divE]
    rw [H,div_mul_cancel₀ _ (hP t ht).ne']
  have hg1 : deriv g x=1 := by rw [(hG x hx).deriv,he x hx]; ring
  have hv1 (t : ℝ) (ht : b < t) : HasDerivAt v 1 t := by
    let l := fun u => u-b+B b+F b*W b
    have H : HasDerivAt l 1 t :=
      (((hasDerivAt_id t).sub_const b).add_const (B b)).add_const (F b*W b)
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu0 : 0 ≤ u := hb.trans (mem_Ioi.mp hu).le
    simp [v,l,B,F,LoeffenRenaud2010.barrierValue,not_lt_of_ge hu0,not_le_of_gt (mem_Ioi.mp hu)]
  have hv2 : iteratedDeriv 2 v x=0 := by
    simp only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
    have H : deriv v =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hbx] with t ht
      exact (hv1 t ht).deriv
    rw [H.deriv_eq]
    simp
  have hCurv : X.σ^2/2*iteratedDeriv 2 v x ≤ X.σ^2/2*iteratedDeriv 2 g x := by
    rw [hv2,mul_zero]
    by_cases hσ : X.σ=0
    · simp [hσ]
    · have hleft : ∀ᶠ t in 𝓝[<] x, deriv g t ≤ deriv g x := by
        have hn : Ioi b ∈ 𝓝[<] x := nhdsWithin_le_nhds (Ioi_mem_nhds hbx)
        filter_upwards [hn,self_mem_nhdsWithin (s := Iio x) (a := x)] with t ht ht'
        have ht0 : 0 < t := hb.trans_lt ht
        have h := mul_le_mul_of_nonneg_right (hAnti ht hbx ht'.le) (hP t ht0).le
        change F x*deriv W t ≤ F t*deriv W t at h
        rw [he t ht0] at h
        rw [(hG t ht0).deriv,hg1]
        linarith
      have h := LoeffenRenaud2010.Bridges.barrier_touch_left_curvature (deriv g) x
        (deriv (deriv g) x) (hg2 hσ).hasDerivAt hleft
      simp only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) h
  have hJ (y : ℝ) (hy : y < 0) : v (x+y)-g (x+y) ≤ v x-g x :=
    hcmp.2 _ (by linarith)
  have h := LoeffenRenaud2010.Bridges.barrier_tangent_generator_comparison X v g q x hq hcmp.1
    ((hv1 x hbx).deriv.trans hg1.symm) hCurv hJ hvI hgI
  rwa [hgRes] at h
