-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4TransportFeedbackGridCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:02:45.571306+00:00
-- url     : https://prove2.me/submissions/b37383dc-bdc1-4aff-9e57-0dac49aeac2f

import Theorems.hex_b2.hex_c8.Thm_Renaud2019_Parisian_Bridges_m4TransportFeedbackGridPolicy
import Theorems.hex_55.hex_be.Thm_Renaud2019_Parisian_Bridges_m4MeasurableFeedbackGridPayoff
import Theorems.hex_31.hex_8b.Thm_Renaud2019_Parisian_Bridges_m4FinitePolicyAtomicCash
import Theorems.hex_14.hex_e7.Thm_Renaud2019_Parisian_Bridges_m4NoDividendGridIntervalDiscount
import Theorems.hex_62.hex_82.Thm_Renaud2019_Parisian_Bridges_m4TransportPathPolicyFactor
import Theorems.hex_9c.hex_68.Thm_Renaud2019_Parisian_Bridges_progressiveOccupationDiscount
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators Classical
noncomputable section
set_option autoImplicit false

/-- A chosen zero-start finite feedback rule delayed to a finite stopped
contact attains the exact product of its zero-start payoff and the
weighted stopped contact probability. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x p q : ℝ) (s : Ω → ℝ≥0) (h : ℝ≥0) (hh : 0 < h) (n : ℕ) (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (hContact : ∀ ω ∈ E, x+L.X (s ω) ω = 0)
    (a : ℕ → ℝ → ℝ) (ha : ∀ i, Measurable (a i))
    (hFund : ∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) :
    let g (i : ℕ) := (i:ℝ≥0)*h
    let B (f : ℝ≥0 → ℝ) : ℕ → ℝ := Nat.rec 0
      (fun i b => b+a i (f (g i)-b))
    let d (i : ℕ) (f : ℝ≥0 → ℝ) := a i (f (g i)-B f i)
    let D0 (t : ℝ≥0) (f : ℝ≥0 → ℝ) := ∑ i : Fin n, if g i < t then d i f else 0
    let v (f : ℝ≥0 → ℝ) := ∑ i : Fin n, ENNReal.ofReal (d i f)*ENNReal.ofReal (Real.exp
      (-q*(g i:ℝ)-p*(negativeOccupation (fun t (_ : Unit) => f t-D0 t f) (g i) ()).toReal))
    ∃ D, IsParisianPolicy L x D ∧ occupationPolicyValue L p q x D =
      (∫⁻ ω, if ω ∈ E then ENNReal.ofReal (Real.exp (-q*(s ω:ℝ)
        -p*(negativeOccupation (fun t ξ => x+L.X t ξ) (s ω) ω).toReal)) else 0 ∂P) *
        (∫⁻ ω, v (fun t => L.X t ω) ∂P) := by
  dsimp only
  let g (i : ℕ) := (i:ℝ≥0)*h
  let B (f : ℝ≥0 → ℝ) : ℕ → ℝ := Nat.rec 0 (fun i b => b+a i (f (g i)-b))
  let d (i : ℕ) (f : ℝ≥0 → ℝ) := a i (f (g i)-B f i)
  let D0 (t : ℝ≥0) (f : ℝ≥0 → ℝ) := ∑ i : Fin n, if g i < t then d i f else 0
  let v (f : ℝ≥0 → ℝ) := ∑ i : Fin n, ENNReal.ofReal (d i f)*ENNReal.ofReal (Real.exp
    (-q*(g i:ℝ)-p*(negativeOccupation (fun t (_ : Unit) => f t-D0 t f) (g i) ()).toReal))
  let Y (ω : Ω) (t : ℝ≥0) := L.X (s ω+t) ω-L.X (s ω) ω
  let D (t : ℝ≥0) (ω : Ω) := ∑ i : Fin n, if s ω+g i < t then
    E.indicator (fun ξ => d i (Y ξ)) ω else 0
  let U := riskProcess L x D
  let W (t : ℝ≥0) (ω : Ω) := ENNReal.ofReal
    (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
  let W₀ (t : ℝ≥0) (ω : Ω) := ENNReal.ofReal
    (Real.exp (-q*(t:ℝ)-p*(negativeOccupation (fun t ξ => x+L.X t ξ) t ω).toReal))
  let w (ω : Ω) := if ω ∈ E then W₀ (s ω) ω else 0
  let gs (i : Fin n) (ω : Ω) := s ω+g i
  let ds (i : Fin n) := E.indicator (fun ω => d i (Y ω))
  have hD₀ := Bridges.m4TransportFeedbackGridPolicy L x s h hh n E hS hE hContact a ha hFund
  let B' : ℕ → Ω → ℝ := Nat.rec (fun _ => 0)
    (fun i b ω => b ω+a i (Y ω (g i)-b ω))
  let d' (i : ℕ) (ω : Ω) := a i (Y ω (g i)-B' i ω)
  let D' (t : ℝ≥0) (ω : Ω) := ∑ i : Fin n, if gs i ω < t then E.indicator (d' i) ω else 0
  have hBB (i : ℕ) (ω : Ω) : B' i ω = B (Y ω) i := by
    induction i with
    | zero => rfl
    | succ k ih =>
      change B' k ω+a k (Y ω (g k)-B' k ω) =
        B (Y ω) k+a k (Y ω (g k)-B (Y ω) k)
      rw [ih]
  have hd' (i : ℕ) : d' i = (fun ω => d i (Y ω)) := by
    funext ω
    change a i (Y ω (g i)-B' i ω) = a i (Y ω (g i)-B (Y ω) i)
    rw [hBB]
  have hDD : D' = D := by
    funext t ω
    change (∑ i : Fin n, if gs i ω < t then E.indicator (d' i) ω else 0) = _
    simp only [hd',D,gs]
  have haD : IsParisianPolicy L x D := hDD ▸ (show IsParisianPolicy L x D' from hD₀.1)
  have hA (ω : Ω) : (dividendMeasure D ω).restrict (Ici (0:ℝ)) =
      Measure.sum (fun i : Fin n => ENNReal.ofReal (ds i ω) • Measure.dirac (gs i ω:ℝ)) := by
    have H := hD₀.2.2.2.1 ω
    change (dividendMeasure D' ω).restrict (Ici (0:ℝ)) =
      Measure.sum (fun i : Fin n => ENNReal.ofReal (E.indicator (d' i) ω) • Measure.dirac (gs i ω:ℝ)) at H
    simpa only [hDD,hd',ds] using H
  have hBefore (t : ℝ≥0) (ω : Ω) (ht : t ≤ s ω) : D t ω = 0 := by
    rw [← hDD]
    exact hD₀.2.1 t ω ht
  have hAfter (ω : Ω) (t : ℝ≥0) (he : ω ∈ E) : D (s ω+t) ω = D0 t (Y ω) := by
    have H := hD₀.2.2.1 ω t he
    change D' (s ω+t) ω = ∑ i : Fin n, if g i < t then d' i ω else 0 at H
    simpa only [hDD,hd',D0] using H
  obtain ⟨G,hG,hGVal⟩ := Bridges.m4MeasurableFeedbackGridPayoff h n 0 p q a ha hFund
  have hV (f : ℝ≥0 → ℝ) (hf : ∀ t, ContinuousWithinAt f (Ici t) t) : G f = v f := by
    simpa only [v,d,D0,B,g,zero_add] using hGVal f hf
  have hs : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0)) := by simpa using hS 0
  have he : MeasurableSet[hs.measurableSpace] E := by
    have hs_eq : (fun ω => ((s ω+((0:ℕ):ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)) =
        (fun ω => (s ω : WithTop ℝ≥0)) := by funext ω; simp <;> rfl
    exact ((hS 0).measurableSpace_mono hs (le_of_eq hs_eq)) _ (hE 0)
  have hw : Measurable[hs.measurableSpace] w := by
    have H := Bridges.progressiveOccupationDiscount (fun t ξ => x+L.X t ξ)
      (fun t => measurable_const.add (L.adapted t))
      (fun ω t => continuousWithinAt_const.add (L.rightCont ω t)) p q
    have hW := measurable_stoppedValue H hs
    have heq : stoppedValue W₀ (fun ω => (s ω : WithTop ℝ≥0)) = (fun ω => W₀ (s ω) ω) := by
      funext ω
      rfl
    change Measurable[hs.measurableSpace] (stoppedValue W₀ (fun ω => (s ω : WithTop ℝ≥0))) at hW
    rw [heq] at hW
    change Measurable[hs.measurableSpace] (fun ω => if ω ∈ E then W₀ (s ω) ω else (0 : ℝ≥0∞))
    exact Measurable.ite he hW measurable_const
  have hY (ω : Ω) (u : ℝ≥0) : ContinuousWithinAt (Y ω) (Ici u) u := by
    have H : Continuous (fun t : ℝ≥0 => s ω+t) := continuous_const.add continuous_id
    exact ((L.rightCont ω (s ω+u)).comp H.continuousWithinAt
      (fun z hz => add_le_add_right (show u ≤ z from hz) _)).sub continuousWithinAt_const
  have hEq (ω : Ω) (he : ω ∈ E) (i : Fin n) :
      W (gs i ω) ω = W₀ (s ω) ω * ENNReal.ofReal (Real.exp
        (-q*(g i:ℝ)-p*(negativeOccupation (fun t (_ : Unit) => Y ω t-D0 t (Y ω)) (g i) ()).toReal)) := by
    have hP : negativeOccupation U (s ω) ω =
        negativeOccupation (fun t ξ => x+L.X t ξ) (s ω) ω := by
      unfold negativeOccupation
      congr 1
      ext t
      constructor <;> rintro ⟨h0,h1,h2⟩ <;> refine ⟨h0,h1,?_⟩ <;>
        simpa [U,riskProcess,hBefore t.toNNReal ω (Real.toNNReal_le_iff_le_coe.mpr h1)] using h2
    have H (t : ℝ≥0) : U (s ω+t) ω = Y ω t-D0 t (Y ω) := by
      change x+L.X (s ω+t) ω-D (s ω+t) ω = _
      rw [hAfter ω t he]
      unfold Y
      linarith only [hContact ω he]
    have hM : Measurable (fun t => U t ω) :=
      (measurable_const.add ((chat04_levy_joint_time_state_measurable L).comp
        (measurable_id.prodMk measurable_const))).sub
        (haD.2.1.comp (measurable_id.prodMk measurable_const))
    have hLocal := Bridges.m4NoDividendGridIntervalDiscount
      (fun t => U t ω) (fun t => Y ω t-D0 t (Y ω)) hM (s ω) (g i) 0 p q
      (fun t _ _ => by simpa only [zero_add] using H t)
    have hLift (t : ℝ≥0) : negativeOccupation (fun r (_ : Unit) => U r ω) t () =
        negativeOccupation U t ω := rfl
    simpa only [W,W₀,gs,zero_add,hLift,hP] using hLocal
  refine ⟨D,haD,?_⟩
  rw [Bridges.m4FinitePolicyAtomicCash L x p q D haD n gs ds hA]
  calc
    _ = ∫⁻ ω, w ω*G (Y ω) ∂P := by
      apply lintegral_congr
      intro ω
      by_cases he' : ω ∈ E
      · rw [show w ω = W₀ (s ω) ω from if_pos he',hV (Y ω) (hY ω)]
        simp only [ds,Set.indicator_of_mem he',v,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change ENNReal.ofReal (d i (Y ω))*W (gs i ω) ω = _
        rw [hEq ω he' i]
        ac_rfl
      · simp [w,ds,he']
    _ = (∫⁻ ω, w ω ∂P) * (∫⁻ ω, G (fun t => L.X t ω) ∂P) :=
      Bridges.m4TransportPathPolicyFactor L s hs w hw G hG
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro ω
      exact hV _ (L.rightCont ω)
