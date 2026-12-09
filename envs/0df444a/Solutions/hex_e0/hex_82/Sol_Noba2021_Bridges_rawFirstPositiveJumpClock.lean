-- Prove2me | solution 1 for Noba2021.Bridges.rawFirstPositiveJumpClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:16:22.959958+00:00
-- url     : https://prove2.me/submissions/fc68c212-27fc-4127-8545-e29170a18bb0

import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_d5.hex_15.Thm_Noba2021_Bridges_gridPositiveJumpEventMeasurable
import Theorems.hex_8f.hex_2a.Thm_Noba2021_Bridges_uniformGridDetectsPositiveJump
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

theorem solution :
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      (∀ p : ℝ≥0 → ℝ,
        let δ (T : ℝ≥0) (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
        let e (T : ℝ≥0) (n i : ℕ) := Real.toNNReal ((i:ℝ)*δ T n)
        let O (T : ℝ≥0) := ∃ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i < n+1,
          1/((m:ℝ)+1)<p (e T n (i+1))-p (e T n i)
        G p=⨅ r : ℚ, if 0<(r:ℝ) ∧ O (Real.toNNReal (r:ℝ))
          then (Real.toNNReal (r:ℝ):ℝ≥0∞) else ⊤) ∧
      ∀ p : ℝ≥0 → ℝ, IsCadlag p → p 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else p x.toNNReal
        G p=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0<s ∧ Function.leftLim Y s < Y s}) := by
  classical
  let δ (T : ℝ≥0) (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
  let e (T : ℝ≥0) (n i : ℕ) := Real.toNNReal ((i:ℝ)*δ T n)
  let O (T : ℝ≥0) (p : ℝ≥0 → ℝ) :=
    ∃ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i < n+1,
      1/((m:ℝ)+1)<p (e T n (i+1))-p (e T n i)
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) := ⊤
  have hO (T : ℝ≥0) : MeasurableSet {p | O T p} := by
    exact Noba2021.Bridges.gridPositiveJumpEventMeasurable F
      (fun s p => p s) (fun s => measurable_pi_apply s) T
  let G (p : ℝ≥0 → ℝ) : ℝ≥0∞ :=
    ⨅ r : ℚ, if 0<(r:ℝ) ∧ O (Real.toNNReal (r:ℝ)) p
      then (Real.toNNReal (r:ℝ):ℝ≥0∞) else ⊤
  have hG : Measurable G := Measurable.iInf (fun r => Measurable.ite
    ((MeasurableSet.const _).inter (hO _)) measurable_const measurable_const)
  refine ⟨G,hG,fun _ => rfl,?_⟩
  intro p hp hzero
  let Y (s : ℝ) := if s<0 then 0 else p s.toNNReal
  let L := Function.leftLim Y
  have HY := Noba2021.Bridges.initialAtomPathHyp p hp 0 1 (by norm_num)
  have hR : ∀ t, ContinuousWithinAt Y (Ici t) t := by simpa [Y] using HY.rc
  have hL (s : ℝ) : Tendsto Y (𝓝[<] s) (𝓝 (L s)) := by
    obtain ⟨l,hl⟩ := HY.ll s
    have H : Tendsto Y (𝓝[<] s) (𝓝 l) := by simpa [Y] using hl
    have he := leftLim_eq_of_tendsto H
    simpa only [L,he] using H
  have hY₀ : Y 0=0 := by simp [Y,hzero]
  have hL₀ : L 0=0 := by
    have H : Tendsto Y (𝓝[<] (0:ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (if_pos (show s<0 from hs)).symm
    exact leftLim_eq_of_tendsto H
  have hOcc (T : ℝ≥0) (hT : 0<T) :
      O T p ↔ ∃ s ∈ Ioc (0:ℝ) (T:ℝ),L s<Y s := by
    have hTc : 0<(T:ℝ) := by exact_mod_cast hT
    have H := Noba2021.Bridges.uniformGridDetectsPositiveJump Y L (T:ℝ) hTc hR hL (by simp [hY₀,hL₀])
    have hY (n i : ℕ) : Y ((i:ℝ)*δ T n)=p (e T n i) := by
      unfold Y e
      rw [if_neg (not_lt_of_ge (by unfold δ; positivity))]
    dsimp only at H
    unfold O
    simp_rw [← hY]
    simpa only [δ,Nat.cast_add,Nat.cast_one] using H.symm
  let E := (fun s : ℝ => (s.toNNReal:ℝ≥0∞)) '' {s : ℝ | 0<s ∧ L s<Y s}
  change G p=sInf E
  apply eq_of_forall_gt_iff
  intro b
  unfold G
  rw [iInf_lt_iff,sInf_lt_iff]
  constructor
  · rintro ⟨r,hr⟩
    split_ifs at hr with h
    · have hT : 0<Real.toNNReal (r:ℝ) := Real.toNNReal_pos.mpr h.1
      obtain ⟨s,hs,hJ⟩ := (hOcc _ hT).mp h.2
      refine ⟨(s.toNNReal:ℝ≥0∞),⟨s,⟨hs.1,hJ⟩,rfl⟩,?_⟩
      have hh := Real.toNNReal_mono (show s≤((Real.toNNReal (r:ℝ):ℝ≥0):ℝ) from hs.2)
      rw [Real.toNNReal_coe] at hh
      exact (WithTop.coe_le_coe.mpr hh).trans_lt hr
    · exact (not_lt_of_ge le_top hr).elim
  · rintro ⟨_,⟨s,hs,rfl⟩,hb⟩
    have hR : ∃ r : ℚ, s<(r:ℝ) ∧ (Real.toNNReal (r:ℝ):ℝ≥0∞)<b := by
      by_cases h : b=⊤
      · obtain ⟨r,hr⟩ := exists_rat_gt s
        exact ⟨r,hr,h.symm ▸ WithTop.coe_lt_top _⟩
      · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
        have hst' : s.toNNReal<t := WithTop.coe_lt_coe.mp (ht.symm ▸ hb)
        have hst : s<(t:ℝ) := by
          have hh : (s.toNNReal:ℝ)<(t:ℝ) := by exact_mod_cast hst'
          simpa only [Real.coe_toNNReal _ hs.1.le] using hh
        obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hst
        have hrt : Real.toNNReal (r:ℝ)<t := by
          have hp : (0:ℝ)<(r:ℝ) := hs.1.trans hr
          exact_mod_cast (show (Real.toNNReal (r:ℝ):ℝ)<(t:ℝ) by
            rwa [Real.coe_toNNReal _ hp.le])
        exact ⟨r,hr,ht ▸ WithTop.coe_lt_coe.mpr hrt⟩
    obtain ⟨r,hr,hb'⟩ := hR
    have hr₀ : 0<(r:ℝ) := hs.1.trans hr
    have ho := (hOcc _ (Real.toNNReal_pos.mpr hr₀)).mpr
      ⟨s,⟨hs.1,by simpa only [Real.coe_toNNReal _ hr₀.le] using hr.le⟩,hs.2⟩
    exact ⟨r,by rwa [if_pos ⟨hr₀,ho⟩]⟩
