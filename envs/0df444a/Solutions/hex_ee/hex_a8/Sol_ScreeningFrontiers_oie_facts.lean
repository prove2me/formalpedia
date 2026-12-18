-- Prove2me | solution 1 for ScreeningFrontiers.oie_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:32.061713+00:00
-- url     : https://prove2.me/submissions/1a6cad0d-df48-45a2-922b-a8867f51bbc0

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set ScreeningFrontiers Filter Topology


theorem oiefacts_le_ext {tl th : ℝ} (h : tl < th) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc tl th))
    (hg : ContinuousOn g (Icc tl th)) (hle : ∀ t ∈ Ioo tl th, f t ≤ g t) :
    ∀ t ∈ Icc tl th, f t ≤ g t := by
  intro t ht
  have hcl : t ∈ closure (Ioo tl th) := by rw [closure_Ioo h.ne]; exact ht
  have hne : (𝓝[Ioo tl th] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact le_of_tendsto_of_tendsto ((hf t ht).mono Ioo_subset_Icc_self)
    ((hg t ht).mono Ioo_subset_Icc_self) (eventually_nhdsWithin_of_forall hle)

theorem oiefacts_deriv_nonneg {tl th : ℝ} {f : ℝ → ℝ} {d t : ℝ} (ht : t ∈ Ioo tl th)
    (hd : HasDerivWithinAt f d (Icc tl th) t) (hm : MonotoneOn f (Icc tl th)) : 0 ≤ d := by
  have hD : HasDerivAt f d t := hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  apply ge_of_tendsto hD.tendsto_slope_zero_right
  have hI : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 (th - t) := Ioo_mem_nhdsGT (by linarith [ht.2])
  filter_upwards [hI] with h hh
  have : f t ≤ f (t + h) := hm ⟨ht.1.le, ht.2.le⟩ ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
    (by linarith [hh.1])
  simp only [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hh.1.le) (by linarith)

theorem oiefacts_strict {tl th : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc tl th, HasDerivWithinAt f (f' t) (Icc tl th) t)
    (hpos : ∀ t ∈ Ioo tl th, 0 < f' t) : StrictMonoOn f (Icc tl th) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc tl th)
  · exact fun t ht => (hd t ht).continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact hpos t ht

theorem solution {X : Type*} [TopologicalSpace X] (tl th : ℝ) (o : X)
    (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt) (Y : Set X) (hoY : o ∈ Y)
    (hOIE : HasOIE v vt tl th Y) :
    IsTotalOn (surplusLE v tl th) Y ∧ (∀ y ∈ Y, surplusLE v tl th o y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, surplusLE v tl th x y → x ≠ y →
        StrictMonoOn (fun t => v y t - v x t) (Icc tl th) := by
  obtain ⟨htlth, -, hvo, -, -, hder, hmono⟩ := hM
  obtain ⟨S, ξ, hYS, hlt, hmd, htri⟩ := hOIE
  have hcont : ∀ x, ContinuousOn (v x) (Icc tl th) := fun x t ht => (hder x t ht).continuousWithinAt
  have hIoo : (Ioo tl th).Nonempty := nonempty_Ioo.mpr htlth
  have hLTLE : ∀ x y, surplusLT v tl th x y → surplusLE v tl th x y := fun x y h =>
    oiefacts_le_ext htlth (hcont x) (hcont y) (fun t ht => (h t ht).le)
  have hLTnot : ∀ x y, surplusLT v tl th x y → ¬ surplusLE v tl th y x := by
    intro x y h h'
    obtain ⟨t, ht⟩ := hIoo
    exact absurd (h' t (Ioo_subset_Icc_self ht)) (not_le.mpr (h t ht))
  have hLTne : ∀ x y, surplusLT v tl th x y → x ≠ y := by
    intro x y h e
    subst e
    exact hLTnot x x h (fun t _ => le_rfl)
  obtain ⟨s0, hs0, hξ0⟩ : ∃ s0 ∈ S, ξ s0 = o := by rw [hYS] at hoY; exact hoY
  have hs0lt : ∀ s ∈ S, ξ s ≠ o → s0 < s := by
    intro s hs hne
    rcases lt_trichotomy s0 s with h | h | h
    · exact h
    · exact absurd (by rw [← h, hξ0]) hne
    · exfalso
      have hm := hmd s hs s0 hs0 h
      rw [hξ0] at hm
      have h1 := hm ⟨le_rfl, htlth.le⟩ ⟨htlth.le, le_rfl⟩ htlth.le
      have h2 := hmono (ξ s) hne ⟨le_rfl, htlth.le⟩ ⟨htlth.le, le_rfl⟩ htlth
      simp only [hvo] at h1
      linarith
  have hoLE : ∀ y ∈ Y, surplusLE v tl th o y := by
    intro y hy
    rw [hYS] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    by_cases hne : ξ s = o
    · rw [hne]; intro t _; exact le_rfl
    · have := hLTLE _ _ (hlt s0 hs0 s hs (hs0lt s hs hne))
      rwa [hξ0] at this
  have hvo' : ∀ t ∈ Ioo tl th, vt o t = 0 := by
    intro t ht
    have h1 : HasDerivAt (v o) (vt o t) t :=
      (hder o t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hfun : v o = fun _ => (0:ℝ) := funext hvo
    rw [hfun] at h1
    exact h1.unique (hasDerivAt_const t 0)
  refine ⟨⟨fun x _ t _ => le_rfl, ?_, ?_, ?_⟩, hoLE, ?_⟩
  · intro x hx y hy hxy hyx
    rw [hYS] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', rfl⟩ := hy
    rcases lt_trichotomy s s' with h | h | h
    · exact absurd hyx (hLTnot _ _ (hlt s hs s' hs' h))
    · rw [h]
    · exact absurd hxy (hLTnot _ _ (hlt s' hs' s hs h))
  · intro x _ y _ z _ hxy hyz t ht
    exact (hxy t ht).trans (hyz t ht)
  · intro x hx y hy
    rw [hYS] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', rfl⟩ := hy
    rcases lt_trichotomy s s' with h | h | h
    · exact Or.inl (hLTLE _ _ (hlt s hs s' hs' h))
    · left; rw [h]; intro t _; exact le_rfl
    · exact Or.inr (hLTLE _ _ (hlt s' hs' s hs h))
  · intro x hx y hy hxy hne
    rw [hYS] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', rfl⟩ := hy
    have hss' : s < s' := by
      rcases lt_trichotomy s s' with h | h | h
      · exact h
      · exact absurd (by rw [h]) hne
      · exact absurd hxy (hLTnot _ _ (hlt s' hs' s hs h))
    by_cases hxo : ξ s = o
    · have hyo : ξ s' ≠ o := fun e => hne (hxo.trans e.symm)
      rw [hxo]
      simp only [hvo, sub_zero]
      exact hmono _ hyo
    have h0s := hs0lt s hs hxo
    apply oiefacts_strict (f' := fun t => vt (ξ s') t - vt (ξ s) t)
      (fun t ht => (hder _ t ht).sub (hder _ t ht))
    intro t ht
    have htI : t ∈ Icc tl th := Ioo_subset_Icc_self ht
    have hT := htri s0 hs0 s hs s' hs' h0s hss' t ht
    unfold incLogDeriv at hT
    rw [hξ0, hvo, hvo' t ht, sub_zero, sub_zero] at hT
    have hvx : 0 < v (ξ s) t := by
      have := hlt s0 hs0 s hs h0s t ht
      rwa [hξ0, hvo] at this
    have hvtx : 0 ≤ vt (ξ s) t :=
      oiefacts_deriv_nonneg ht (hder _ t htI) (hmono _ hxo).monotoneOn
    have hden : 0 < v (ξ s') t - v (ξ s) t := sub_pos.mpr (hlt s hs s' hs' hss' t ht)
    have hq : 0 < (vt (ξ s') t - vt (ξ s) t) / (v (ξ s') t - v (ξ s) t) :=
      lt_of_le_of_lt (div_nonneg hvtx hvx.le) hT
    exact (div_pos_iff_of_pos_right hden).mp hq
