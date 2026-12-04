-- Prove2me | solution 1 for GlobalTheory.JSW.smoothSpan_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:35:22.8408+00:00
-- url     : https://prove2.me/submissions/b88346d8-dcde-4a4c-93bb-64e4c71c9f30

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Theorems.hex_05.hex_95.Thm_GlobalTheory_JSW_smoothInf_mem_smoothSpan
import Theorems.hex_86.hex_d8.Thm_GlobalTheory_JSW_exists_smoothInf_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep
namespace GlobalTheory.JSW
theorem _root_.solution (π : CuspSub E a) : smoothSpan π ≠ ⊥ := by
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot π.ne_bot
  obtain ⟨g, hg⟩ : ∃ g, φ.1 g ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (Subtype.ext (funext h))
  obtain ⟨f, hf, h⟩ := exists_smoothInf_ne_zero φ.2 hg
  intro hb
  have := smoothInf_mem_smoothSpan π hf hφ
  rw [hb, Submodule.mem_bot] at this
  exact h (congrFun this g)
end GlobalTheory.JSW
