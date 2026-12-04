-- Prove2me | solution 1 for rogozinActualRealLadderExponentFromComplexV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:02:36.493426+00:00
-- url     : https://prove2.me/submissions/7caf180c-b356-4636-b8de-6dc4737690e0

import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (k : ℂ → ℂ → ℂ)
    (hK : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*k a b))
    (hCon : ContinuousOn (fun ab : ℂ × ℂ => k ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) :
    let K (a b : ℝ) := (k (a:ℂ) (b:ℂ)).re
    (∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
          b*runningMaximum X (t.untopD 0) w) ∂P) = Real.exp (-(r:ℝ)*K a b)) ∧
    (∀ b : ℝ, 0 ≤ b → Tendsto (fun a => K a b) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (K 0 b))) := by
  dsimp only
  constructor
  · intro a b ha hb r
    let f (w : Ω) : ℝ := let t := inverseLocalTime L r w
      if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
        b*runningMaximum X (t.untopD 0) w)
    have hF : (∫ w, (f w : ℂ) ∂P) = Complex.exp (-(↑(r : ℝ) : ℂ)*k (a:ℂ) (b:ℂ)) := by
      rw [← hK (a:ℂ) (b:ℂ) (by simpa using ha) (by simpa using hb) r]
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp only [f]
      split_ifs
      · simp
      · rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
    rw [integral_complex_ofReal] at hF
    have hNorm := congrArg (fun z : ℂ => ‖z‖) hF
    have hf : 0 ≤ ∫ w, f w ∂P := integral_nonneg (fun w => by
      dsimp only [f]; split_ifs <;> positivity)
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf,Complex.norm_exp,
      Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero] at hNorm
    exact hNorm
  · intro b hb
    let f (a : ℝ) : ℂ × ℂ := ((a:ℂ),(b:ℂ))
    have hF : ContinuousWithinAt f (Ici 0) 0 :=
      (Complex.continuous_ofReal.prodMk continuous_const).continuousWithinAt
    have hMap : MapsTo f (Ici 0) {ab : ℂ × ℂ | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} := by
      intro a ha
      exact ⟨by simpa [f] using ha,by simpa [f] using hb⟩
    have h := hCon (f 0) (hMap (mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)))
    have h' := Complex.continuous_re.continuousAt.comp_continuousWithinAt (h.comp hF hMap)
    exact h'.mono (Ioi_subset_Ici_self)
