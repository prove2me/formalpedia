-- Prove2me | solution 1 for Noba2021.theorem5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:19:45.462685+00:00
-- url     : https://prove2.me/submissions/11610a50-80ab-4685-bdd2-51f8cba29955
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Theorems.hex_cd.hex_84.Thm_Noba2021_lemma3_3
import Theorems.hex_62.hex_c4.Thm_Noba2021_lemma5_4
import Theorems.hex_09.hex_05.Thm_Noba2021_lemma5_5
import Theorems.hex_5a.hex_d0.Thm_Noba2021_lemma5_8
import Theorems.hex_fc.hex_43.Thm_Noba2021_proposition5_2
import Theorems.hex_5d.hex_52.Thm_Noba2021_Bridges_verifyBarrierFromNonnegativeBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q)
    (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
    let a := candidate M q β;
      Eligible M a ∧ ∀ x : ℝ,
        Admissible M q x (barrier M a x) ∧
        value P q β (barrier M a x) = (v M q β a x : EReal) ∧
        optimalValue M q β x = value P q β (barrier M a x) := by
  dsimp only
  let a := candidate M q β
  let w := v M q β a
  have ha : Eligible M a := (Noba2021.candidate_properties P F M hM q hq hreg β hβ).2.2.2.1
  have hs : Slopes w β := (Noba2021.lemma5_5 P F M hM q hq hreg β hβ).1
  have hneg : ∀ x ≤ 0, w x = w 0 + β*x :=
    (Noba2021.lemma5_4 P F M hM q hq β a ha).2.2
  obtain ⟨d,e,h₁,h₂,hI,_,hZero,hNonpos⟩ := Noba2021.lemma5_8 P F M hM q hq hreg β hβ
  have hg (x : ℝ) (hx : 0 < x) : Integrable (jumpIntegrand w d x) M.ν ∧
      generator M w d e x - q*w x ≤ 0 := by
    refine ⟨(hI x hx).2.2,?_⟩
    rcases lt_or_ge x a with hlt | hge
    · exact (hZero x ⟨hx,hlt⟩).le
    · exact hNonpos x hx hge
  have hpos := Noba2021.proposition5_2 P F M hM q hq β hβ w d e h₁ h₂ hs hg
  refine Noba2021.Bridges.verifyBarrierFromNonnegativeBound M q a β ha ?_ hpos hneg
  intro x
  rcases ha with h | ⟨h,hBV⟩
  · exact Noba2021.lemma3_2 P F M hM q hq a x h
  · simpa only [h] using Noba2021.lemma3_3 P F M hM q hq x hBV
