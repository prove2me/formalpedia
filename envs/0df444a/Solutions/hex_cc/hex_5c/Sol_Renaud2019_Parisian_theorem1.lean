-- Prove2me | solution 1 for Renaud2019.Parisian.theorem1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:45:57.825812+00:00
-- url     : https://prove2.me/submissions/7345e052-7a0b-4fd9-963a-d11a35c68806
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d1.hex_d2.Thm_Renaud2019_Parisian_proposition1
import Theorems.hex_c3.hex_b0.Thm_Renaud2019_Parisian_proposition2
import Theorems.hex_7b.hex_d6.Thm_Renaud2019_Parisian_generator_harmonic
import Theorems.hex_39.hex_65.Thm_Renaud2019_Parisian_generator_above
import Theorems.hex_9b.hex_35.Thm_Renaud2019_Parisian_lemma1
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

open Renaud2019.Parisian

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L) :
IsOptimalBarrier L p q (parisianBarrier L p q W) ∧
    ∀ x : ℝ, optimalValue L p q x =
      ENNReal.ofReal (barrierProfile L p q W (parisianBarrier L p q W) x) := by
  let b := parisianBarrier L p q W
  let f := barrierProfile L p q W b
  have hb : 0 ≤ b := (proposition2 L hL p q hp hq W hW hpositiveRoot hlc).2.1
  obtain ⟨hharm, hgrad, hreg, hnonneg, hzero⟩ :=
    generator_harmonic L hL p q hp hq W hW hpositiveRoot hlc
  have habove := generator_above L hL p q hp hq W hW hpositiveRoot hlc
  have hvalue : RealisesValue L p q f (fun x => barrierStrategy L x b) :=
    ⟨hnonneg, fun x => proposition1 L hL p q hp hq W hW b x hb⟩
  have hgen : ∀ x : ℝ, killedGenerator L p q f x ≤ 0 := by
    intro x
    rcases lt_trichotomy x 0 with hn | hz | hp'
    · exact (hharm x (Or.inl hn)).le
    · simpa only [hz] using hzero
    · by_cases hxb : x ≤ b
      · exact (hharm x (Or.inr ⟨hp', hxb⟩)).le
      · exact habove x (lt_of_not_ge hxb)
  have hopen := lemma1 L hL p q hp hq f (fun x => barrierStrategy L x b)
    hvalue hreg hgen hgrad
  exact ⟨⟨hb, fun x => ⟨(hvalue.2 x).1, hopen x⟩⟩,
    fun x => (hopen x).symm.trans (hvalue.2 x).2⟩
