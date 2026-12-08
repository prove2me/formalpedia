-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_expected_frozen_grid_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:24:15.624251+00:00
-- url     : https://prove2.me/submissions/3279166c-6104-44d6-9eee-08c141941d95

import Theorems.hex_17.hex_cb.Thm_LoeffenRenaud2010_Bridges_actual_frozen_reserve_polynomial_step
import Theorems.hex_ae.hex_f3.Thm_LoeffenRenaud2010_Bridges_actual_frozen_grid_path_budget
import Theorems.hex_c5.hex_4a.Thm_LoeffenRenaud2010_Bridges_expected_active_cell_budget
import Theorems.hex_f4.hex_1f.Thm_LoeffenRenaud2010_Bridges_discounted_interior_cell_cash_contact
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal BigOperators _root_.Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (x q α B e : ℝ) (hq : 0 ≤ q) (hα : 0 ≤ α)
    (he : 0 ≤ e) (hxB : x ≤ B)
    (J : ℕ) (c : ℕ → ℝ)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0)
    (N : ℕ) (m : Ω → ℕ) (hm : ∀ ω, m ω ≤ N)
    (hStop : ∀ i < N, MeasurableSet[𝓕 (u i)] {ω | i < m ω})
    (hA0 : ∀ ω, 0 ≤ x-rightLimit D 0 ω)
    (hPost : ∀ ω i, i < m ω → 0 ≤ x+X.X (u i) ω-rightLimit D (u i) ω)
    (hPre : ∀ ω i, i+1 < m ω →
      x+X.X (u (i+1)) ω-rightLimit D (u i) ω ≤ B)
    (hActive : ∀ ω i, i < m ω → x+X.X (u i) ω-rightLimit D (u i) ω ≤ B)
    (hMono : ∀ ω, Monotone (fun i => rightLimit D (u i) ω)) :
    let f := fun z => ∑ j ∈ Finset.range J, c j*Real.exp ((j:ℝ)*z)
    let V := fun i ω => Real.exp (-q*(u i:ℝ)) * f (x+X.X (u i) ω-rightLimit D (u i) ω)
    let W := fun i ω => Real.exp (-q*(u (i+1):ℝ)) * f (x+X.X (u (i+1)) ω-rightLimit D (u i) ω)
    let Cash := fun ω => α*rightLimit D 0 ω+
      ∑ i ∈ Finset.range (m ω-1), α*(Real.exp (-q*(u (i+1):ℝ)) *
        (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω))
    let Term := fun ω => if m ω = 0 then V 0 ω else W (m ω-1) ω
    (ContDiff ℝ 1 f) →
    (∀ z ∈ Icc 0 B, α ≤ deriv f z) →
    (∀ i < N, ∀ z ∈ Icc 0 B, (∑ j ∈ Finset.range J,
      c j * Real.exp ((j:ℝ)*z) *
        (Real.exp (((u (i+1)-u i : ℝ≥0):ℝ)*(X.ψ (j:ℝ)-q))-1)) ≤
          e * ((u (i+1)-u i : ℝ≥0):ℝ)) →
    Integrable Cash P → Integrable Term P →
    (∫ ω, Cash ω ∂P)+(∫ ω, Term ω ∂P) ≤
      f x+∑ i ∈ Finset.range N, e*((u (i+1)-u i : ℝ≥0):ℝ) := by
  letI : IsProbabilityMeasure P := X.isProbability
  classical
  intro f V W Cash Term hf hG hStep hCash hTerm
  let cell := fun i ω => W i ω - V i ω
  let err := fun i => e*((u (i+1)-u i : ℝ≥0):ℝ)
  have hc : ∀ i < N, Integrable (fun ω => if i < m ω then cell i ω else 0) P ∧
      (∫ ω, if i < m ω then cell i ω else 0 ∂P) ≤ err i := by
    intro i hi
    let A := {ω | i < m ω}
    obtain ⟨hI,hJ,hE⟩ :=
      LoeffenRenaud2010.Bridges.actual_frozen_reserve_polynomial_step X D hD
        (Finset.range J) c (fun j : ℕ => (j:ℝ)) (fun _ _ => by positivity)
        (u i) (u (i+1)) (hu (Nat.le_succ i)) x q A (hStop i hi)
    refine ⟨?_,?_⟩
    · simpa only [A,mem_setOf_eq,cell,V,W,f,neg_mul] using hI
    let Jc := fun ω => if i < m ω then Real.exp (-(q*(u i:ℝ)))*
      ∑ j ∈ Finset.range J, c j*Real.exp ((j:ℝ)*(x+X.X (u i) ω-rightLimit D (u i) ω))*
        (Real.exp (((u (i+1)-u i : ℝ≥0):ℝ)*(X.ψ (j:ℝ)-q))-1) else 0
    have H : (∫ ω, if i < m ω then cell i ω else 0 ∂P) = ∫ ω, Jc ω ∂P := by
      simpa only [A,mem_setOf_eq,cell,V,W,f,neg_mul,Jc] using hE
    rw [H]
    calc
      _ ≤ ∫ _ω : Ω, err i ∂P := by
        apply integral_mono (show Integrable Jc P by simpa [Jc,A] using hJ) (integrable_const _)
        intro ω
        by_cases h : i < m ω
        · have hz := hStep i hi _ ⟨hPost ω i h,hActive ω i h⟩
          simp only [Jc,if_pos h]
          have hExp : Real.exp (-(q*(u i:ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq (by positivity)))
          exact (mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)).trans
            (mul_le_of_le_one_left (by positivity) hExp)
        · simp only [Jc,if_neg h]
          dsimp [err]
          positivity
      _ = _ := by simp
  refine LoeffenRenaud2010.Bridges.expected_active_cell_budget P N m hm Cash Term cell
    (f x) err hCash hTerm (fun i hi => (hc i hi).1) (fun i hi => (hc i hi).2) ?_
  refine ae_of_all _ ?_
  intro ω
  by_cases h : m ω = 0
  · have H := dividendStrategy_le_rightLimit D hD ω 0
    rw [hD.1 ω] at H
    have H' := (LoeffenRenaud2010.Bridges.discounted_interior_cell_cash_contact f α B q 0 0
      x (rightLimit D 0 ω) hα H (hA0 ω) hxB hf.continuous
      (fun z hz => hf.differentiable (by norm_num) z) hG hf.continuous_deriv_one.continuousOn hq le_rfl).1
    dsimp [Cash,Term,V]
    simp [h,hu0,X.X_zero] at H' ⊢
    linarith
  · have hpos : 1 ≤ m ω := Nat.pos_of_ne_zero h
    let k := m ω-1
    have hk : k+1=m ω := Nat.sub_add_cancel hpos
    have hp := LoeffenRenaud2010.Bridges.actual_frozen_grid_path_budget X D hD x q α B
      hq hα f hf hG u hu hu0 k ω (hA0 ω) hxB
      (fun i hi => hPost ω (i+1) (by omega))
      (fun i hi => hPre ω i (by omega)) (hMono ω)
    change W k ω + Cash ω ≤ f x+∑ i ∈ Finset.range (k+1), cell i ω at hp
    rw [hk] at hp
    change Cash ω + (if m ω=0 then V 0 ω else W k ω) ≤ _
    rw [if_neg h,add_comm]
    exact hp
