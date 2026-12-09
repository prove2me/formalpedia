-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.scaleMonotoneContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:54.445941+00:00
-- url     : https://prove2.me/submissions/1e707302-693b-4d82-8be8-220c3ae8d24c

import Theorems.hex_6f.hex_5a.Thm_Renaud2019_Parisian_Bridges_secondScaleBasic
import Theorems.hex_9d.hex_4c.Thm_Renaud2019_Parisian_Bridges_secondScaleOrderBoundary

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    let θ := phi L (p+q)
    let Z := parisianScale L p q W
    0 < θ ∧ L.ψ θ = p+q ∧ Continuous Z ∧ Monotone Z ∧
      (∀ x, 0 < Z x) ∧ (∀ x ≤ 0, Z x = Real.exp (θ*x)) := by
  let θ := phi L (p+q)
  let Z := parisianScale L p q W
  obtain ⟨hθ,hroot,_,hn,hTail,hD⟩ := Bridges.secondScaleBasic L hL p q hp hq W hW
  have hθq : q < L.ψ θ := by change L.ψ θ = p+q at hroot; rw [hroot]; linarith
  have hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0) :=
    by simpa only [neg_mul] using (hW.2.2.2.2 θ hθ.le hθq).1
  have hMon : Monotone W := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact hW.2.2.2.1 ha (ha.trans hab) hab
    · rw [hW.1 a (lt_of_not_ge ha)]
      by_cases hb : 0 ≤ b
      · exact hW.2.1 b hb
      · rw [hW.1 b (lt_of_not_ge hb)]
  have hPos (x : ℝ) (hx : 0 ≤ x) : Z x = Real.exp (θ*x)-
      p*(∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y) := by
    unfold Z parisianScale secondScale
    rw [if_pos hx,AvramDividend.Penalty2015.exponentialScale,if_neg (not_lt_of_ge hx),hroot]
    ring
  obtain ⟨_,hzc,hzm,hzp⟩ := Bridges.secondScaleOrderBoundary W Z p θ hp hθ hMon
    hW.2.2.1 hI hn hPos hTail hD
  exact ⟨hθ,hroot,hzc,hzm,hzp,hn⟩
