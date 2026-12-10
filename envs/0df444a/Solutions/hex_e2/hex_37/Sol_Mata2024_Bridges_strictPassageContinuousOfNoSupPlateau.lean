-- Prove2me | solution 1 for Mata2024.Bridges.strictPassageContinuousOfNoSupPlateau
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:00:25.536374+00:00
-- url     : https://prove2.me/submissions/f12c941d-c9a6-4729-9f8b-3932852c43c9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_6f.hex_b4.Thm_Noba2021_Bridges_strictPassageRightLevelContinuous
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (p : ℝ≥0→ℝ) (hp : IsCadlag p) (h0 : p 0=0) (a : ℝ) (ha : 0<a)
    (h : ¬∃ u v : ℝ≥0,u<v ∧ ∀ t∈Ioo u v,LevyExtrema.SBA.runSup p t=a) :
    @ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove (fun t (_ : Unit) => p t) b ()) a := by
  let T (b : ℝ) : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => p t) b ()
  have hM : Monotone T := by
    intro x y hxy
    unfold T firstAbove
    apply sInf_le_sInf
    rintro u ⟨t,ht,hy,rfl⟩
    exact ⟨t,ht,hxy.trans_lt hy,rfl⟩
  let l : ℝ≥0∞ := ⨆ b : Iio a,T b
  have hL : l≤T a := iSup_le (fun b => hM b.2.le)
  have he : l=T a := by
    refine le_antisymm hL ?_
    by_contra hn
    have H := lt_of_not_ge hn
    obtain ⟨u,hu,hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp H
    obtain ⟨v,hv,hv'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hu'
    have huv : u<v := ENNReal.coe_lt_coe.mp hv
    apply h ⟨u,v,huv,?_⟩
    intro t ht
    let B := p '' Icc 0 t
    have hs : B.Nonempty := ⟨p 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
    obtain ⟨C,hC,hpC⟩ := Noba2021.Bridges.cadlagCompactBound p hp t
    have hB : BddAbove B := ⟨C,by
      rintro s ⟨w,hw,rfl⟩
      exact (le_abs_self _).trans (hpC w hw.2)⟩
    have hp1 : sSup B≤a := by
      apply csSup_le hs
      rintro y ⟨s,hs,rfl⟩
      by_contra! hsa
      have hh : 0<s := by
        by_contra! hz
        rw [show s=0 from le_antisymm hz bot_le,h0] at hsa
        exact ha.not_ge hsa.le
      have ht₀ : (t:ℝ≥0∞)<T a := (ENNReal.coe_lt_coe.mpr ht.2).trans hv'
      have hh₀ : T a≤(s:ℝ≥0∞) := sInf_le ⟨s,hh,hsa,rfl⟩
      exact ht₀.not_ge (hh₀.trans (ENNReal.coe_le_coe.mpr hs.2))
    have hp2 : a ≤ sSup B := by
      by_contra! hsa
      let x : Iio a := ⟨(sSup B+a)/2,by change (sSup B+a)/2 < a; linarith⟩
      have hx : T x < (t:ℝ≥0∞) :=
        ((le_iSup (fun b : Iio a => T b) x).trans hu.le).trans_lt (ENNReal.coe_lt_coe.mpr ht.1)
      change sInf {y : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0<s ∧ (x:ℝ)<p s ∧ y=(s:WithTop ℝ≥0)} <
        (t:WithTop ℝ≥0) at hx
      obtain ⟨y,⟨s,hs,hsx,rfl⟩,hy⟩ := sInf_lt_iff.mp hx
      have hs' : s<t := WithTop.coe_lt_coe.mp hy
      have hB' : p s ≤ sSup B := le_csSup hB ⟨s,⟨bot_le,hs'.le⟩,rfl⟩
      change (sSup B+a)/2<p s at hsx
      linarith
    exact le_antisymm hp1 hp2
  change ContinuousAt T a
  apply continuousAt_iff_continuous_left'_right'.mpr
  refine ⟨?_,Noba2021.Bridges.strictPassageRightLevelContinuous p a⟩
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have hy' : y<l := he.symm ▸ hy
    obtain ⟨b,hb⟩ := lt_iSup_iff.mp hy'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds b.2)] with t ht
    exact hb.trans_le (hM ht.le)
  · intro y hy
    filter_upwards [self_mem_nhdsWithin (a:=a) (s:=Iio a)] with t ht
    exact (hM ht.le).trans_lt hy
