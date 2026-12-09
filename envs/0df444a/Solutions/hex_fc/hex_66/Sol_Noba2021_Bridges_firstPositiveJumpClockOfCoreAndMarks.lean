-- Prove2me | solution 1 for Noba2021.Bridges.firstPositiveJumpClockOfCoreAndMarks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:42:48.964101+00:00
-- url     : https://prove2.me/submissions/05c3fde3-041d-47ac-bd11-eeaf0c789cc6

import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Y J : ℝ≥0 → ℝ) (s : ℝ≥0) (hs : 0<s) (hY : IsCadlag Y)
    (hBefore : ∀ t<s,J t=0) (hMark : 0<J s)
    (hNo : ∀ t l : ℝ, 0<t → Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal) (𝓝[<] t) (𝓝 l) →
      Y t.toNNReal≤l)
    (hAt : Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y s))) :
    let V (t : ℝ) := if t<0 then 0 else Y t.toNNReal + J t.toNNReal
    sInf ((fun t : ℝ => (t.toNNReal:ℝ≥0∞)) ''
      {t : ℝ | 0<t ∧ Function.leftLim V t < V t})=(s:ℝ≥0∞) := by
  dsimp only
  let V (t : ℝ) := if t<0 then 0 else Y t.toNNReal + J t.toNNReal
  let X (t : ℝ) := if t<0 then 0 else Y t.toNNReal
  let E := (fun t : ℝ => (t.toNNReal:ℝ≥0∞)) '' {t : ℝ | 0<t ∧ Function.leftLim V t < V t}
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have he (t : ℝ) (ht : t < (s:ℝ)) : V t=X t := by
    by_cases hz : t<0
    · simp [V,X,hz]
    · have hlt : t.toNNReal<s := by
        exact_mod_cast (show (t.toNNReal:ℝ)<(s:ℝ) by rw [Real.coe_toNNReal _ (le_of_not_gt hz)]; exact ht)
      simp [V,X,hz,hBefore _ hlt]
  have hLs : Function.leftLim V (s:ℝ)=Y s := by
    apply leftLim_eq_of_tendsto
    apply hAt.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he _ ht).symm
  have hVs : V (s:ℝ)=Y s+J s := by simp [V,hs'.not_gt]
  have hS : (s:ℝ≥0∞) ∈ E := by
    refine ⟨(s:ℝ),⟨hs',?_⟩,?_⟩
    · rw [hLs,hVs]
      exact lt_add_of_pos_right _ hMark
    · simp
  change sInf E=(s:ℝ≥0∞)
  apply le_antisymm (sInf_le hS)
  apply le_sInf
  rintro _ ⟨t,⟨ht,hJ⟩,rfl⟩
  apply WithTop.coe_le_coe.mpr
  by_contra! hlt
  have hlt' : t<(s:ℝ) := by
    have H : (t.toNNReal:ℝ)<(s:ℝ) := by exact_mod_cast hlt
    simpa only [Real.coe_toNNReal _ ht.le] using H
  obtain ⟨l,hl⟩ := (Noba2021.Bridges.initialAtomPathHyp Y hY 0 1 (by norm_num)).ll t
  have hXL : Tendsto X (𝓝[<] t) (𝓝 l) := by simpa [X] using hl
  have hVL : Tendsto V (𝓝[<] t) (𝓝 l) := hXL.congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (he u ((show u<t from hu).trans hlt')).symm)
  rw [leftLim_eq_of_tendsto hVL,he _ hlt'] at hJ
  exact (not_lt_of_ge (hNo t l ht hXL)) (by simpa [X,ht.not_gt] using hJ)
