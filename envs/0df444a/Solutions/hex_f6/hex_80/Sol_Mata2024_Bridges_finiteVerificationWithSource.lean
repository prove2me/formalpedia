-- Prove2me | solution 1 for Mata2024.Bridges.finiteVerificationWithSource
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:43:27.415892+00:00
-- url     : https://prove2.me/submissions/c58269c6-c5ef-4b35-b9ee-907116138339

import Theorems.hex_f0.hex_1a.Thm_Mata2024_Bridges_discountedSourceStep
import Theorems.hex_a3.hex_71.Thm_Mata2024_Bridges_finiteGridSourceLedger
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_78.hex_f7.Thm_Noba2021_Bridges_discountedMeshError
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β)
    (π : Policy Ω) (hπ : Admissible M q x π)
    (f : ℝ → ℝ) (hf : Slopes f β) (T : ℝ≥0) (e p : ℝ → ℝ)
    (he : ∀ t, 0 ≤ e t) (hErr : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0))
    (hStep : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ y ≥ 0,
      (∫ ω, f (y+M.X t ω) ∂P)-f y ≤ (t:ℝ)*(q*f y-p y+e t))
    (hp : ∀ s, Integrable (fun ω => p (reserve M x π s ω)) P) (B : ℝ)
    (hPay : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1),
      Real.exp (-q*(k:ℝ)*((T:ℝ)/((n:ℝ)+1)))*((T:ℝ)/((n:ℝ)+1))*
        (∫ ω,p (reserve M x π ((k:ℝ≥0)*(T/((n:ℝ≥0)+1))) ω) ∂P))
      atTop (𝓝 B)) :
    let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
      ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
    V π.L < ⊤ ∧ V π.R < ⊤ ∧ (V π.L).toReal-β*(V π.R).toReal+
      Real.exp (-q*(T:ℝ))*f 0+B ≤ f x := by
  dsimp only
  let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
    ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
  let C := |f 0|
  let d (n : ℕ) := T/((n:ℝ≥0)+1)
  let δ (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
  let E (n : ℕ) := δ n*e (δ n)+C*(Real.exp (q*δ n)-(1+q*δ n))
  have hdEq (n : ℕ) : (d n:ℝ)=δ n := by simp [d,δ]
  have hC : 0 ≤ C := abs_nonneg _
  have hmin (y : ℝ) (hy : 0 ≤ y) : -C ≤ f y := by
    change -|f 0| ≤ f y
    linarith [(hf 0 y hy).1,neg_abs_le (f 0)]
  obtain ⟨hE,hEL⟩ := Noba2021.Bridges.discountedMeshError q C hq hC T e he hErr
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_zero,div_eq_mul_inv,one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
  let W (n k : ℕ) := Real.exp (-q*(k:ℝ)*δ n)*δ n*
    (∫ ω, p (reserve M x π (((k:ℝ≥0)*(d n))) ω) ∂P)
  have hStep' : ∀ᶠ n : ℕ in atTop, ∀ y ≥ 0, (∫ ω, f (y+M.X (d n) ω) ∂P) ≤
      Real.exp (q*(δ n))*(f y+E n-(δ n)*(Real.exp (-q*δ n)*p y)) := by
    filter_upwards [hd.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
    intro y hy
    by_cases hz : d n=0
    · have hδz : δ n=0 := by rw [← hdEq,hz,NNReal.coe_zero]
      simp [hz,hδz,E,M.levy.start_zero]
    · have h1 : d n≤1 := by exact_mod_cast (show (d n:ℝ)≤1 from (hdEq n).trans_le hn.le)
      have hPos : 0<d n := pos_iff_ne_zero.mpr hz
      have H (z : ℝ) (hz : 0≤z) := hStep (d n) hPos h1 z hz
      simp_rw [hdEq n] at H
      exact (Mata2024.Bridges.discountedSourceStep
        (fun z => ∫ ω,f (z+M.X (d n) ω) ∂P) f p q (δ n) (e (δ n)) C hq
        (by unfold δ; positivity) (he _) hC hmin H).2 y hy
  have hGrid (n : ℕ) : ((n+1:ℕ):ℝ≥0)*d n=T := by
    dsimp [d]
    push_cast
    rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  have H : ∀ᶠ n : ℕ in atTop, V π.L < ⊤ ∧ V π.R < ⊤ ∧
      Real.exp (-q*δ n)*(V π.L).toReal-β*(V π.R).toReal +
        Real.exp (-q*(T:ℝ))*f 0 +
        Real.exp (-q*δ n)*(∑ k ∈ Finset.range (n+1), W n k) ≤ f x+((n:ℝ)+1)*E n := by
    filter_upwards [hStep'] with n hn
    let pn (y : ℝ) := Real.exp (-q*δ n)*p y
    have hpn (t : ℝ≥0) : Integrable (fun ω => pn (reserve M x π t ω)) P := (hp t).const_mul _
    have H := Mata2024.Bridges.finiteGridSourceLedger M hM q x β hq hβ π hπ f hf (d n)
      (E n) (hE n) pn hpn (fun y hy => by rw [hdEq]; exact hn y hy) (n+1)
    dsimp only at H
    have H' : ((n:ℝ≥0)+1)*d n=T := by simpa only [Nat.cast_succ] using hGrid n
    simp only [Nat.cast_succ,H',V,hdEq] at H
    refine ⟨H.1,H.2.1,?_⟩
    convert H.2.2 using 1
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [pn,W]
    rw [integral_const_mul]
    ring
  obtain ⟨n,hn⟩ := H.exists
  refine ⟨hn.1,hn.2.1,?_⟩
  have he0 : Tendsto (fun n => Real.exp (-q*δ n)) atTop (𝓝 1) := by
    have E := Real.continuous_exp.continuousAt.tendsto.comp (hd.const_mul (-q))
    simpa only [mul_zero,Real.exp_zero,Function.comp_def] using E
  have hWP : Tendsto (fun n => ∑ k ∈ Finset.range (n+1), W n k) atTop (𝓝 B) := by
    exact hPay
  have hL : Tendsto (fun n => Real.exp (-q*δ n)*(V π.L).toReal-
      β*(V π.R).toReal + Real.exp (-q*(T:ℝ))*f 0 +
      Real.exp (-q*δ n)*(∑ k ∈ Finset.range (n+1), W n k)) atTop
      (𝓝 ((V π.L).toReal-β*(V π.R).toReal+Real.exp (-q*(T:ℝ))*f 0+B)) := by
    simpa only [one_mul] using (((he0.mul_const (V π.L).toReal).sub
      (tendsto_const_nhds (x := β*(V π.R).toReal))).add_const
        (Real.exp (-q*(T:ℝ))*f 0)).add (he0.mul hWP)
  have hRight : Tendsto (fun n : ℕ => f x+((n:ℝ)+1)*E n) atTop (𝓝 (f x)) := by
    simpa only [add_zero] using hEL.const_add (f x)
  exact le_of_tendsto_of_tendsto hL hRight (H.mono (fun _ hn => hn.2.2))
