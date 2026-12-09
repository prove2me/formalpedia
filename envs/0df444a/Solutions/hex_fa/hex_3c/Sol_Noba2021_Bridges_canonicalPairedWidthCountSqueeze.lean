-- Prove2me | solution 1 for Noba2021.Bridges.canonicalPairedWidthCountSqueeze
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:05:58.623354+00:00
-- url     : https://prove2.me/submissions/8cb00f7d-777b-4cf1-a2c4-bbd7b28fca6b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_cb.hex_fd.Thm_Noba2021_Bridges_stieltjesDifferenceFromNonnegativeIncrement
import Theorems.hex_96.hex_26.Thm_Noba2021_Bridges_wideEpisodeCashCountLower
import Theorems.hex_ba.hex_bf.Thm_Noba2021_Bridges_narrowEpisodeCashCountUpper
import Theorems.hex_85.hex_02.Thm_Noba2021_Bridges_discountedCumulativeCountSandwich
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (a b q : ℝ) (ha : 0<a) (hab : a<b) (hq : 0<q)
    (L R U V : StieltjesFunction ℝ)
    (hnL : ∀ t<0,L t=0) (hnR : ∀ t<0,R t=0)
    (hwL : ∀ t<0,U t=0) (hwR : ∀ t<0,V t=0)
    (hL0 : 0 ≤ L 0-U 0) (hR0 : 0 ≤ R 0-V 0)
    (hLm : Monotone (fun u : ℝ≥0 => L u-U u))
    (hRm : Monotone (fun u : ℝ≥0 => R u-V u))
    (A B C D : ℕ → WithTop ℝ≥0)
    (hAB : ∀ n, A n ≤ B n ∧ B n ≤ A (n+1)) (hCD : ∀ n, C n ≤ D n ∧ D n ≤ C (n+1))
    (hFA : ∀ t : ℝ≥0, ∃ n, (t:WithTop ℝ≥0)<A n)
    (hFC : ∀ t : ℝ≥0, ∃ n, (t:WithTop ℝ≥0)<C n) :
    let S (t : ℝ≥0) := Y t-L t+R t
    let T (t : ℝ≥0) := Y t-U t+V t
    (∀ t, S t∈Icc 0 a ∧ T t∈Icc 0 b ∧ T t-S t∈Icc 0 (b-a)) →
    (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<A 0 → L t=U t ∧ R t=V t) →
    (∀ (n : ℕ) (s : ℝ≥0), A n=(s:WithTop ℝ≥0) → S s=a ∧ R s=leftLim R (s:ℝ) ∧
        ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<B n → R t=R s) →
    (∀ (n : ℕ) (s : ℝ≥0), B n=(s:WithTop ℝ≥0) → S s=0 ∧ L s=leftLim L (s:ℝ) ∧
        ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<A (n+1) → L t=L s) →
    (∀ (n : ℕ) (s : ℝ≥0), C n=(s:WithTop ℝ≥0) → T s=b) →
    (∀ (n : ℕ) (s : ℝ≥0), D n=(s:WithTop ℝ≥0) → T s=0) →
    let dL (t : ℝ≥0) := (L t-U t)/(b-a)
    let dR (t : ℝ≥0) := (R t-V t)/(b-a)
    (∑' n, ENNReal.ofReal (disc q (C n))) ≤ discountedIntegral q dL ∧
    discountedIntegral q dL ≤ (∑' n, ENNReal.ofReal (disc q (A n))) ∧
    (∑' n, ENNReal.ofReal (disc q (D n))) ≤ discountedIntegral q dR ∧
    discountedIntegral q dR ≤ (∑' n, ENNReal.ofReal (disc q (B n))) := by
  dsimp only
  intro hg hpre hnU hnD hwU hwD
  let S (t : ℝ≥0) := Y t-L t+R t
  let T (t : ℝ≥0) := Y t-U t+V t
  let ε := b-a
  have he : 0<ε := sub_pos.mpr hab
  obtain ⟨L',hL',hLn,hLconst,hLatom⟩ :=
    Noba2021.Bridges.stieltjesDifferenceFromNonnegativeIncrement L U hnL hwL hL0 hLm
  obtain ⟨R',hR',hRn,hRconst,hRatom⟩ :=
    Noba2021.Bridges.stieltjesDifferenceFromNonnegativeIncrement R V hnR hwR hR0 hRm
  have hGap (t : ℝ≥0) : L' t-R' t=T t-S t := by rw [hL',hR']; unfold T S; ring
  have hGap' (t : ℝ) : L' t-R' t∈Icc 0 ε := by
    rcases lt_or_ge t 0 with ht|ht
    · rw [hLn _ ht,hRn _ ht,sub_zero]
      exact ⟨le_rfl,he.le⟩
    · have h := (hg t.toNNReal).2.2
      rw [← hGap,Real.coe_toNNReal t ht] at h
      exact h
  have hs (i : ℕ) (s r : ℝ≥0) (hu : A i=(s:WithTop ℝ≥0)) (hd : B i=(r:WithTop ℝ≥0)) :
      s<r := by
    have H := (hAB i).1
    rw [hu,hd] at H
    refine lt_of_le_of_ne (WithTop.coe_le_coe.mp H) (fun hh => ?_)
    have h₁ := (hnU i s hu).1
    have h₂ := (hnD i r hd).1
    change S s=a at h₁
    change S r=0 at h₂
    exact ha.ne' (h₁.symm.trans (hh ▸ h₂))
  have hr (i : ℕ) (r s : ℝ≥0) (hd : B i=(r:WithTop ℝ≥0)) (hu : A (i+1)=(s:WithTop ℝ≥0)) :
      r<s := by
    have H := (hAB i).2
    rw [hd,hu] at H
    refine lt_of_le_of_ne (WithTop.coe_le_coe.mp H) (fun hh => ?_)
    have h₁ := (hnU (i+1) s hu).1
    have h₂ := (hnD i r hd).1
    change S s=a at h₁
    change S r=0 at h₂
    exact ha.ne' (h₁.symm.trans (hh ▸ h₂))
  have hU (i : ℕ) (s : ℝ≥0) (hu : A i=(s:WithTop ℝ≥0)) :
      R' s=leftLim R' (s:ℝ) ∧ ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<B i → R' t=R' s := by
    refine ⟨hRatom _ (hnU i s hu).2.1,fun t hst ht => ?_⟩
    exact hRconst s t (by exact_mod_cast hst) ((hnU i s hu).2.2 t hst ht)
  have hD (i : ℕ) (s : ℝ≥0) (hd : B i=(s:WithTop ℝ≥0)) :
      L' s=leftLim L' (s:ℝ) ∧ ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<A (i+1) → L' t=L' s := by
    refine ⟨hLatom _ (hnD i s hd).2.1,fun t hst ht => ?_⟩
    exact hLconst s t (by exact_mod_cast hst) ((hnD i s hd).2.2 t hst ht)
  have up := Noba2021.Bridges.narrowEpisodeCashCountUpper L' R' ε he hLn hRn hGap'
    A B hAB hFA hs hr (fun t ht => by rw [hL',hR',(hpre t ht).1,(hpre t ht).2,sub_self,sub_self]; exact ⟨rfl,rfl⟩)
    hU hD
  have low := Noba2021.Bridges.wideEpisodeCashCountLower (fun t : ℝ≥0 => L' t)
    (fun t : ℝ≥0 => R' t) ε he (fun _ _ h => L'.mono (by exact_mod_cast h))
    (fun _ _ h => R'.mono (by exact_mod_cast h))
    (by simpa only [NNReal.coe_zero,hL'] using hL0) (by simpa only [NNReal.coe_zero,hR'] using hR0)
    C D hCD hFC
    (fun n t h => by rw [hGap]; have H : T t=b := hwU n t h; linarith [(hg t).1.2,(hg t).2.2.2])
    (fun n t h => by rw [hGap]; have H : T t=0 := hwD n t h; linarith [(hg t).1.1,(hg t).2.2.1])
  have s (F : StieltjesFunction ℝ) (h₀ : 0 ≤ F 0) :
      Monotone (fun t : ℝ≥0 => F t/ε) ∧ 0 ≤ F 0/ε ∧
        ∀ t : ℝ≥0, ContinuousWithinAt (fun t : ℝ≥0 => F t/ε) (Ici t) t := by
    refine ⟨fun _ _ h => div_le_div_of_nonneg_right (F.mono (by exact_mod_cast h)) he.le,
      div_nonneg h₀ he.le,fun t => ?_⟩
    exact ((F.right_continuous (t:ℝ)).comp NNReal.continuous_coe.continuousWithinAt
      (fun _ h => by exact_mod_cast h)).div_const ε
  have ⟨hLm',hLz,hLc⟩ := s L' (by rwa [hL'])
  have ⟨hRm',hRz,hRc⟩ := s R' (by rwa [hR'])
  have H := Noba2021.Bridges.discountedCumulativeCountSandwich (fun t => L' t/ε)
    hLm' hLz hLc A C q hq (fun t => ⟨(low t).1,(up t).1⟩)
  have K := Noba2021.Bridges.discountedCumulativeCountSandwich (fun t => R' t/ε)
    hRm' hRz hRc B D q hq (fun t => ⟨(low t).2,(up t).2⟩)
  simp_rw [hL'] at H
  simp_rw [hR'] at K
  exact ⟨H.1,H.2,K.1,K.2⟩
