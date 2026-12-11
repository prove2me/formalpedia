-- Prove2me | solution 1 for Mata2024.Bridges.signedCoreAndMarkPaths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:39.387229+00:00
-- url     : https://prove2.me/submissions/6977e31c-b581-461f-a6be-63201a286a12

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_8a.hex_7f.Thm_Mata2024_Bridges_realLeftContactToNNReal
import Theorems.hex_fc.hex_66.Thm_Noba2021_Bridges_firstPositiveJumpClockOfCoreAndMarks
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (Y J : ℝ≥0→ℝ) (s : ℝ≥0) (hs : 0 < s) (hY : IsCadlag Y)
    (hX : IsCadlag (fun t => Y t+J t)) (hBefore : ∀ t < s,J t=0) (hMark : 0 < J s)
    (hNo : ∀ t l : ℝ, 0 < t →
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y u.toNNReal) (𝓝[<] t) (𝓝 l) →
      Y t.toNNReal ≤ l)
    (hAt : Tendsto (fun u : ℝ => if u < 0 then 0 else Y u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y s)))
    (e : ℝ) (he : e*e=1) :
    let U (t : ℝ≥0) := e*Y t
    let V (t : ℝ≥0) := e*(Y t+J t)
    let W (t : ℝ) := if t < 0 then 0 else e*V t.toNNReal
    IsCadlag U ∧ IsCadlag V ∧ IsCadlag (fun t => e*V t) ∧ ContinuousWithinAt U (Iio s) s ∧
    (∀ t < s,V t=U t) ∧ V s=U s+e*J s ∧
    sInf ((fun t : ℝ => (t.toNNReal:ℝ≥0∞)) '' {t : ℝ | 0 < t ∧ Function.leftLim W t < W t}) =
      (s:ℝ≥0∞) := by
  dsimp only
  have lift (p : ℝ≥0→ℝ) (hp : IsCadlag p) : IsCadlag (fun t => e*p t) := by
    intro t
    obtain ⟨h, l, ht⟩ := hp t
    exact ⟨continuousWithinAt_const.mul h,e*l,
      tendsto_const_nhds.mul ht⟩
  have E (t : ℝ≥0) : e*(e*(Y t+J t))=Y t+J t := by rw [← mul_assoc,he,one_mul]
  have C := Mata2024.Bridges.realLeftContactToNNReal Y s hs hAt
  have S := Noba2021.Bridges.firstPositiveJumpClockOfCoreAndMarks Y J s hs hY hBefore hMark hNo hAt
  exact ⟨lift Y hY,lift _ hX,lift _ (lift _ hX),continuousWithinAt_const.mul C,
    fun t ht => by rw [hBefore t ht,add_zero],mul_add _ _ _,by simpa only [E] using S⟩
