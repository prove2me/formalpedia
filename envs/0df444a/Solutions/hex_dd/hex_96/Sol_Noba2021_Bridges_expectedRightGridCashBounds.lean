-- Prove2me | solution 1 for Noba2021.Bridges.expectedRightGridCashBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:00:55.3066+00:00
-- url     : https://prove2.me/submissions/c83f5a62-a6b1-4905-9e9a-5fb40df723f3

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_41.hex_dc.Thm_Noba2021_Bridges_rightGridDiscountedCashBounds
import Theorems.hex_f4.hex_b5.Thm_Noba2021_Bridges_finiteHorizonCashBounds
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (hI : ∀ t, Integrable (A t) P)
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q δ : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    (hmesh : ∀ n, (t (n+1):ℝ) ≤ (t n:ℝ)+δ) (N : ℕ) :
    let V := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (t N:ℝ), ENNReal.ofReal (Real.exp (-q*s))
      ∂(pathMeasure (fun u => A u ω)) ∂P
    let G := (∫ ω, A 0 ω ∂P) + ∑ n ∈ Finset.range N, Real.exp (-q*(t (n+1):ℝ)) *
      (∫ ω, A (t (n+1)) ω-A (t n) ω ∂P)
    V < ⊤ ∧ Real.exp (-q*δ)*V.toReal ≤ G ∧ G ≤ V.toReal := by
  dsimp only
  let V (ω : Ω) := ∫⁻ s in Icc (0:ℝ) (t N:ℝ), ENNReal.ofReal (Real.exp (-q*s))
    ∂(pathMeasure (fun u => A u ω))
  let C := ENNReal.ofReal (Real.exp (-q*δ))
  let k (n : ℕ) (ω : Ω) :=
    Real.exp (-q*(t (n+1):ℝ))*(A (t (n+1)) ω-A (t n) ω)
  let G (ω : Ω) := A 0 ω + ∑ n ∈ Finset.range N, k n ω
  have he (ω : Ω) (hω : Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω) :
      ENNReal.ofReal (G ω) =
        ENNReal.ofReal (A 0 ω) + ∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp (-q*(t (n+1):ℝ))) *
            ENNReal.ofReal (A (t (n+1)) ω-A (t n) ω) := by
    have hk (n : ℕ) : 0 ≤ k n ω := mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (hω.1 (ht (Nat.le_succ n))))
    unfold G
    rw [ENNReal.ofReal_add hω.2 (Finset.sum_nonneg (fun n _ => hk n)),
      ENNReal.ofReal_sum_of_nonneg (fun n _ => hk n)]
    simp_rw [k,ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hB : ∀ᵐ ω ∂P, C*V ω ≤ ENNReal.ofReal (G ω) ∧ ENNReal.ofReal (G ω) ≤ V ω := by
    filter_upwards [hA] with ω ho
    rw [he ω ⟨ho.1,ho.2.1⟩]
    exact Noba2021.Bridges.rightGridDiscountedCashBounds (fun t => A t ω)
      ho.1 ho.2.1 ho.2.2 q δ hq hδ t ht ht0 hmesh N
  have hF : (∫⁻ ω, V ω ∂P) < ⊤ := by
    have H : ∀ᵐ ω ∂P, V ω ≤ ENNReal.ofReal (A (t N) ω) := by
      filter_upwards [hA] with ω ho
      exact (Noba2021.Bridges.finiteHorizonCashBounds (fun t => A t ω)
        ho.1 ho.2.1 ho.2.2 q hq (t N)).2
    exact (lintegral_mono_ae H).trans_lt (hI _).lintegral_lt_top
  have hkI (n : ℕ) : Integrable (k n) P := ((hI _).sub (hI _)).const_mul _
  have hsumI : Integrable (fun ω => ∑ n ∈ Finset.range N, k n ω) P :=
    integrable_finset_sum _ (fun n _ => hkI n)
  have hGI : Integrable G P := (hI 0).add hsumI
  have hGn : 0 ≤ᵐ[P] G := hA.mono fun ω ho => add_nonneg ho.2.1 (Finset.sum_nonneg
    (fun n _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (ho.1 (ht (Nat.le_succ n))))))
  have hReal := ofReal_integral_eq_lintegral_ofReal hGI hGn
  have hGexpand : (∫ ω, G ω ∂P) = (∫ ω, A 0 ω ∂P) +
      ∑ n ∈ Finset.range N, Real.exp (-q*(t (n+1):ℝ))*
        (∫ ω, A (t (n+1)) ω-A (t n) ω ∂P) := by
    unfold G
    rw [integral_add (hI 0) hsumI,integral_finset_sum _ (fun n _ => hkI n)]
    simp_rw [k,integral_const_mul]
  have hp₁ := lintegral_mono_ae (hB.mono fun _ h => h.1)
  have hp₂ := lintegral_mono_ae (hB.mono fun _ h => h.2)
  rw [lintegral_const_mul' C V ENNReal.ofReal_ne_top,← hReal] at hp₁
  rw [← hReal] at hp₂
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp₁
  have h₂ := ENNReal.toReal_mono hF.ne hp₂
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hGn)] at h₁
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hGn)] at h₂
  rw [hGexpand] at h₁ h₂
  exact ⟨hF,h₁,h₂⟩
