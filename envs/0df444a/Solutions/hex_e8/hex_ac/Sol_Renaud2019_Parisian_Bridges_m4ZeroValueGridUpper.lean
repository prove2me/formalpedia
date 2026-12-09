-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ZeroValueGridUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:11:06.866314+00:00
-- url     : https://prove2.me/submissions/bffa8947-3eca-40f9-832d-8693635c7c1b

import Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
import Theorems.hex_50.hex_9a.Thm_Renaud2019_Parisian_Bridges_m4DeterministicDyadicPolicyDensity
import Theorems.hex_0f.hex_41.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridValueBound
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- All-policy zero-start value is bounded by the supremum of finite
dyadic Bellman envelopes, by funded delayed approximation and the exact
finite-grid bound valid for arbitrary history. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (V : ℕ → ℕ → ℝ → ℝ≥0∞) (hV : ∀ n i, Measurable (V n i) ∧ Monotone (V n i)) :
    let N (n : ℕ) := (n+1)*(2:ℕ)^n
    let h (n : ℕ) : ℝ≥0 := ((2:ℝ≥0)^n)⁻¹
    (∀ n i, i < N n → ∀ z a : ℝ, 0 ≤ a → a ≤ max 0 z →
      ENNReal.ofReal a + (∫⁻ ω, ENNReal.ofReal (Real.exp
        (-q*(h n:ℝ)-p*(negativeOccupation (fun t ξ => z-a+L.X t ξ) (h n) ω).toReal)) *
          V n (i+1) (z-a+L.X (h n) ω) ∂P) ≤ V n i z) →
    optimalValue L p q 0 ≤ ⨆ n, V n 0 0 := by
  letI : IsProbabilityMeasure P := L.isProbability
  dsimp only
  intro hBell
  let N (n : ℕ) := (n+1)*(2:ℕ)^n
  let h (n : ℕ) : ℝ≥0 := ((2:ℝ≥0)^n)⁻¹
  let g (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  have hG (n k : ℕ) : 0+(k:ℝ≥0)*h n = g n k := by simp [g,h,div_eq_mul_inv]
  have hPos (n : ℕ) : 0 < h n := by unfold h; positivity
  unfold optimalValue
  apply iSup_le
  intro D
  apply iSup_le
  intro hD
  rw [(occupation_discount L hL p q hp hq).2 0 D hD]
  obtain ⟨Dg,hDg,hFatou⟩ := Bridges.m4DeterministicDyadicPolicyDensity L hL 0 p q hp.le D hD
  refine hFatou.trans (liminf_le_of_frequently_le' (.of_forall fun n => ?_))
  obtain ⟨hPol,d,hd,hd0,hshape⟩ := hDg n
  let s (_ : Ω) : ℝ≥0 := 0
  let E : Set Ω := univ
  have hs (i : ℕ) : IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h n:ℝ≥0):WithTop ℝ≥0)) := by
    have he : (fun ω : Ω => ((s ω+(i:ℝ≥0)*h n:ℝ≥0):WithTop ℝ≥0)) =
        (fun _ : Ω => (((i:ℝ≥0)*h n:ℝ≥0):WithTop ℝ≥0)) := by
      funext ω
      simp only [s,zero_add]
    rw [he]
    exact isStoppingTime_const 𝓕 _
  have hD' : Dg n = (fun t ω => ∑ j : Fin (N n), if s ω+(j:ℝ≥0)*h n < t then d j ω else 0) := by
    funext t ω
    simpa only [s,hG] using hshape t ω
  have hx : ∀ ω ∈ E, (0:ℝ)+L.X (s ω) ω = 0 := by intro ω _; simp [s,L.X_zero]
  have hM (i : Fin (N n)) : Measurable[(hs i).measurableSpace] (d i) := by
    have H (ω : Ω) : (g n i : WithTop ℝ≥0) ≤ ((s ω+(i:ℝ≥0)*h n:ℝ≥0):WithTop ℝ≥0) := by
      rw [show s ω+(i:ℝ≥0)*h n = g n i from hG n i]
    exact (hd i).mono ((isStoppingTime_const 𝓕 (g n i)).measurableSpace_mono (hs i) H) le_rfl
  have H := Bridges.m4FiniteGridValueBound L hL 0 p q hp.le (h n) (hPos n) (N n) s E hs
    (fun _ => MeasurableSet.univ) d hM hd0 (fun _ _ h => (h (mem_univ _)).elim) hx
    (V n) (hV n) (hBell n) (hD' ▸ hPol)
  have hO (ω : Ω) : negativeOccupation (fun t ξ => (0:ℝ)+L.X t ξ) 0 ω = 0 := by
    unfold negativeOccupation
    have H₀ : {t : ℝ | 0 < t ∧ t ≤ ((0:ℝ≥0):ℝ) ∧ (0:ℝ)+L.X t.toNNReal ω < 0} = ∅ :=
      eq_empty_iff_forall_notMem.2 (fun t ht => ht.1.not_ge (by simpa using ht.2.1))
    rw [H₀,measure_empty]
  rw [hD']
  have hb : occupationPolicyValue L p q 0
      (fun t ω => ∑ j : Fin (N n), if s ω+(j:ℝ≥0)*h n < t then d j ω else 0) ≤ V n 0 0 := by
    simpa only [s,E,Set.mem_univ,if_true,hO,NNReal.coe_zero,ENNReal.toReal_zero,mul_zero,
      sub_zero,Real.exp_zero,ENNReal.ofReal_one,lintegral_const,measure_univ,mul_one,one_mul] using H
  exact hb.trans (le_iSup (fun n => V n 0 0) n)
