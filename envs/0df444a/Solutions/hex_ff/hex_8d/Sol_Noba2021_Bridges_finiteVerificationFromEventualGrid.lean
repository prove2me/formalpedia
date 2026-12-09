-- Prove2me | solution 1 for Noba2021.Bridges.finiteVerificationFromEventualGrid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:22:00.763957+00:00
-- url     : https://prove2.me/submissions/fe3f6671-b3aa-49d7-a31b-9bcc77f62e37

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b3.hex_91.Thm_Noba2021_Bridges_finiteGridPolicyLedger
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hw : Slopes w β) (T : ℝ≥0) (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n)
    (hErr : Tendsto (fun n : ℕ => ((n:ℝ)+1)*E n) atTop (𝓝 0))
    (hStep : ∀ᶠ n : ℕ in atTop, ∀ y ≥ 0,
      (∫ ω, w (y+M.X (T/((n:ℝ≥0)+1)) ω) ∂P) ≤
        Real.exp (q*((T:ℝ)/((n:ℝ)+1)))*(w y+E n)) :
    let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
      ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
    V π.L < ⊤ ∧ V π.R < ⊤ ∧
      (V π.L).toReal-β*(V π.R).toReal + Real.exp (-q*(T:ℝ))*w 0 ≤ w x := by
  dsimp only
  let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
    ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
  let δ (n : ℕ) := T/((n:ℝ≥0)+1)
  have he (n : ℕ) : ((n+1:ℕ):ℝ≥0)*δ n = T := by
    dsimp [δ]
    push_cast
    rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  have he' (n : ℕ) : (δ n:ℝ) = (T:ℝ)/((n:ℝ)+1) := by
    simp [δ]
  have H : ∀ᶠ n : ℕ in atTop, V π.L < ⊤ ∧ V π.R < ⊤ ∧
      Real.exp (-q*(δ n:ℝ))*(V π.L).toReal - β*(V π.R).toReal +
        Real.exp (-q*(T:ℝ))*w 0 ≤ w x+((n:ℝ)+1)*E n := by
    filter_upwards [hStep] with n hn
    have H := Noba2021.Bridges.finiteGridPolicyLedger M hM q x β hq hβ π hπ w hw
      (δ n) (E n) (hE n) (fun y hy => by rw [he' n]; exact hn y hy) (n+1)
    dsimp only at H
    have He : ((n:ℝ≥0)+1)*δ n = T := by simpa only [Nat.cast_succ] using he n
    simpa only [Nat.cast_succ,He,V] using H
  obtain ⟨n,hn⟩ := H.exists
  refine ⟨hn.1,hn.2.1,?_⟩
  have htδ : Tendsto (fun n => (δ n:ℝ)) atTop (𝓝 0) := by
    simp_rw [he']
    simpa only [mul_zero,div_eq_mul_inv,one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
  have he0 : Tendsto (fun n => Real.exp (-q*(δ n:ℝ))) atTop (𝓝 1) := by
    have H := Real.continuous_exp.continuousAt.tendsto.comp (htδ.const_mul (-q))
    simpa only [mul_zero,Real.exp_zero,Function.comp_def] using H
  have hL : Tendsto (fun n => Real.exp (-q*(δ n:ℝ))*(V π.L).toReal -
      β*(V π.R).toReal+Real.exp (-q*(T:ℝ))*w 0) atTop
      (𝓝 ((V π.L).toReal-β*(V π.R).toReal+Real.exp (-q*(T:ℝ))*w 0)) := by
    simpa only [one_mul,mul_one] using
      (((he0.const_mul (V π.L).toReal).congr (fun n => mul_comm _ _)).sub
        (tendsto_const_nhds (x := β*(V π.R).toReal))).add_const (Real.exp (-q*(T:ℝ))*w 0)
  have hRight : Tendsto (fun n : ℕ => w x+((n:ℝ)+1)*E n) atTop (𝓝 (w x)) := by
    simpa only [add_zero] using hErr.const_add (w x)
  exact le_of_tendsto_of_tendsto hL hRight (H.mono (fun _ hn => hn.2.2))
