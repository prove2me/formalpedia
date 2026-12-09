-- Prove2me | solution 2 for Renaud2019.Parisian.theorem1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:03:16.30198+00:00
-- url     : https://prove2.me/submissions/889615b7-e309-4700-abbb-df8cfccfe392
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d1.hex_d2.Thm_Renaud2019_Parisian_proposition1
import Theorems.hex_c3.hex_b0.Thm_Renaud2019_Parisian_proposition2
import Theorems.hex_d0.hex_e1.Thm_Renaud2019_Parisian_generator_harmonicV2
import Theorems.hex_39.hex_65.Thm_Renaud2019_Parisian_generator_above
import Theorems.hex_99.hex_e7.Thm_Renaud2019_Parisian_lemma1V2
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
    generator_harmonicV2 L hL p q hp hq W hW hpositiveRoot hlc
  have habove := generator_above L hL p q hp hq W hW hpositiveRoot hlc
  have hvalue : RealisesValue L p q f (fun x => barrierStrategy L x b) :=
    ⟨hnonneg, fun x => proposition1 L hL p q hp hq W hW b x hb⟩
  have hgen : ∀ x : ℝ, (x ≠ 0 ∨ 0 < L.σ ∨ L.BoundedVariation) →
      killedGenerator L p q f x ≤ 0 := by
    intro x hdom
    rcases lt_trichotomy x 0 with hn | hz | hp'
    · exact (hharm x (Or.inl hn)).le
    · subst x
      exact hzero (hdom.resolve_left (by simp))
    · by_cases hxb : x ≤ b
      · exact (hharm x (Or.inr ⟨hp', hxb⟩)).le
      · exact habove x (lt_of_not_ge hxb)
  have hopen := lemma1V2 L hL p q hp hq f (fun x => barrierStrategy L x b)
    hvalue hreg hgen hgrad
  exact ⟨⟨hb, fun x => ⟨(hvalue.2 x).1, hopen x⟩⟩,
    fun x => (hopen x).symm.trans (hvalue.2 x).2⟩
