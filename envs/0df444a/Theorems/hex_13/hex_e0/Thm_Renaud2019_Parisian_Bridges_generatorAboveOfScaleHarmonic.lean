-- Prove2me | Theorems.hex_13.hex_e0.Thm_Renaud2019_Parisian_Bridges_generatorAboveOfScaleHarmonic
-- name    : Renaud2019.Parisian.Bridges.generatorAboveOfScaleHarmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:47:44.889739+00:00
-- url     : https://prove2.me/theorems/13e0fd66-4888-5194-9ec7-2608aea62e39
-- title:
--   Above-barrier killed generator from the harmonic scale tangent
-- statement:
--   For a barrier at a minimizer of a convex scale derivative, compare the barrier profile against the harmonic scale divided by its derivative at the evaluation reserve to obtain the generator inequality above the barrier.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b2.hex_c5.Thm_LoeffenRenaud2010_Bridges_barrier_tangent_generator_comparison
import Theorems.hex_f4.hex_64.Thm_AvramDividend_Classical_levy_generatorIntegrable_const_mul
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem tangentValues (Z g : ℝ → ℝ) (b x : ℝ) (hbx : b < x)
    (hZ : Continuous Z) (hmonoZ : Monotone Z) (hZb : 0 ≤ Z b)
    (hgb : 0 < g b) (hmono : MonotoneOn g (Ici b))
    (hder : ∀ t ∈ Ioo b x, HasDerivAt Z (g t) t) :
    let f := fun y => if y ≤ b then Z y / g b else y-b+Z b/g b
    let j := fun y => Z y / g x
    j x ≤ f x ∧ ∀ y ≤ x, f y - j y ≤ f x - j x := by
  dsimp only
  let T : ℝ → ℝ := fun y => y-b+Z b/g b-Z y/g x
  have hbgx : g b ≤ g x := hmono (mem_Ici.mpr (le_refl b)) (mem_Ici.mpr hbx.le) hbx.le
  have hgx : 0 < g x := hgb.trans_le hbgx
  have hT : MonotoneOn T (Icc b x) := by
    have hc : Continuous T :=
      ((continuous_id.sub continuous_const).add continuous_const).sub
        (hZ.div_const _)
    have hd (t : ℝ) (ht : t ∈ Ioo b x) :
        HasDerivAt T (1 - g t / g x) t :=
      (((hasDerivAt_id t).sub_const b).add_const (Z b/g b)).sub
        ((hder t ht).div_const _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc b x) hc.continuousOn ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd t ht).deriv, sub_nonneg, div_le_iff₀ hgx, one_mul]
      exact hmono (mem_Ici.mpr ht.1.le) (mem_Ici.mpr hbx.le) ht.2.le
  have hbTx : T b ≤ T x := hT ⟨le_rfl, hbx.le⟩ ⟨hbx.le,le_rfl⟩ hbx.le
  have hcoeff : 0 ≤ (g b)⁻¹-(g x)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hgb hbgx)
  have he (y : ℝ) : Z y / g b - Z y / g x =
      Z y * ((g b)⁻¹-(g x)⁻¹) := by simp only [div_eq_mul_inv, mul_sub]
  have hbT : T b = Z b * ((g b)⁻¹-(g x)⁻¹) := by simpa [T] using he b
  have hxT : 0 ≤ T x := by rw [hbT] at hbTx; exact (mul_nonneg hZb hcoeff).trans hbTx
  have hx' : ¬ x ≤ b := not_le.mpr hbx
  constructor
  · rw [if_neg hx', ← sub_nonneg]
    exact hxT
  · intro y hy
    rw [if_neg hx']
    by_cases hyb : y ≤ b
    · rw [if_pos hyb, he]
      exact (mul_le_mul_of_nonneg_right (hmonoZ hyb) hcoeff).trans (hbT ▸ hbTx)
    · rw [if_neg hyb]
      exact hT ⟨le_of_not_ge hyb,hy⟩ ⟨hbx.le,le_rfl⟩ hy

theorem Renaud2019.Parisian.Bridges.generatorAboveOfScaleHarmonic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ)
    (b : ℝ) (hb : 0 ≤ b) :
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    Continuous Z → Monotone Z → 0 ≤ Z b → 0 < g b →
    ConvexOn ℝ (Ici 0) g → (∀ t ≥ 0, g b ≤ g t) →
    (∀ t > 0, HasDerivAt Z (g t) t) →
    (∀ t > 0, L.GeneratorIntegrable Z t ∧ L.generator Z t - q*Z t = 0) →
    (∀ t > b, L.GeneratorIntegrable f t) →
    ∀ x > b, killedGenerator L p q f x ≤ 0 := by sorry
