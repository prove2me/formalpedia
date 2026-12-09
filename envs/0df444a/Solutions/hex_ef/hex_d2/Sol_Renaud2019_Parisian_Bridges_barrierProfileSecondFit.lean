-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.barrierProfileSecondFit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:57:11.604048+00:00
-- url     : https://prove2.me/submissions/34d0531c-3071-40f4-947b-53d9e3427209

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (b : ℝ) (hb : 0 < b) :
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    0 < g b → (∀ t > 0, HasDerivAt Z (g t) t) → HasDerivAt g 0 b →
    deriv f b = 1 ∧ iteratedDeriv 2 f b = 0 ∧ iteratedDeriv 2 Z b = 0 := by
  dsimp only
  intro hgb hZ hgd
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let f := barrierProfile L p q W b
  let a : ℝ → ℝ := fun y => y-b+Z b/g b
  have ha (t : ℝ) : HasDerivAt a 1 t :=
    ((hasDerivAt_id t).sub_const b).add_const (Z b/g b)
  have hc : f b = a b := by simp [f, a, barrierProfile, Z, g]
  have hdfleft (t : ℝ) (ht : 0 < t) (htb : t < b) : deriv f t = g t/g b := by
    have he : f =ᶠ[𝓝 t] fun y => Z y/g b := by
      filter_upwards [Iio_mem_nhds htb] with y hy
      exact if_pos (le_of_lt hy)
    exact (((hZ t ht).div_const _).congr_of_eventuallyEq he).deriv
  have hdfright (t : ℝ) (hbt : b < t) : deriv f t = 1 := by
    have he : f =ᶠ[𝓝 t] a := by
      filter_upwards [Ioi_mem_nhds hbt] with y hy
      exact if_neg (not_le.mpr hy)
    exact ((ha t).congr_of_eventuallyEq he).deriv
  have hdf : HasDerivAt f 1 b := by
    have hl : HasDerivWithinAt f 1 (Iic b) b := by
      have hh : HasDerivAt (fun y => Z y/g b) 1 b := by
        simpa [Z, g, ne_of_gt hgb] using (hZ b hb).div_const (g b)
      exact hh.hasDerivWithinAt.congr (fun _ hy => if_pos hy) (if_pos le_rfl)
    have hr : HasDerivWithinAt f 1 (Ici b) b := by
      apply (ha b).hasDerivWithinAt.congr _ hc
      intro y hy
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy'
      · exact hc
      · exact if_neg (not_le.mpr hy')
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  have hZd₂ : iteratedDeriv 2 Z b = 0 := by
    have hZg : deriv Z =ᶠ[𝓝 b] g := by
      filter_upwards [Ioi_mem_nhds hb] with y hy
      exact (hZ y hy).deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hZg.deriv_eq, show deriv g b = 0 from hgd.deriv]
  have hddf : HasDerivAt (deriv f) 0 b := by
    have hl : HasDerivWithinAt (deriv f) 0 (Iic b) b := by
      have hh : HasDerivAt (fun y => g y/g b) 0 b := by simpa using hgd.div_const (g b)
      apply hh.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)]
          with y hy hy0
        rcases lt_or_eq_of_le (mem_Iic.mp hy) with hy' | hy'
        · exact hdfleft y hy0 hy'
        · subst y
          rw [show deriv f b = 1 from hdf.deriv, div_self hgb.ne']
      · rw [show deriv f b = 1 from hdf.deriv, div_self hgb.ne']
    have hr : HasDerivWithinAt (deriv f) 0 (Ici b) b := by
      apply (hasDerivAt_const b (1 : ℝ)).hasDerivWithinAt.congr _ hdf.deriv
      intro y hy
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy'
      · exact hdf.deriv
      · exact hdfright y hy'
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  refine ⟨hdf.deriv, ?_, hZd₂⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact hddf.deriv
