-- Prove2me | Theorems.hex_07.hex_06.Thm_PositivityTheory_Xgn_TestFactsBaseChange_span_two
-- name    : PositivityTheory.Xgn.TestFactsBaseChange.span_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:52:37.443137+00:00
-- url     : https://prove2.me/theorems/0706c2b7-85f4-5315-a1f4-b4d8c82974e6
-- title:
--   Test Facts Base Change: span two
-- statement:
--   The Test Facts Base Change construction uses the span two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestFactsBaseChange.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestFactsBaseChange.lean#L44-L52

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_8c.hex_97.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestFactsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestFactsBaseChange

theorem PositivityTheory.Xgn.TestFactsBaseChange.span_two {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C]
    [Algebra Ω C] (R₁ : Subalgebra o Ω) (RC : Subalgebra o C)
    (h : ∀ a ∈ R₁, algebraMap Ω C a ∈ RC) (ι κ : Type) (S : Set ((ι → Ω) × (κ → Ω))) :
    spanOver RC (Prod.map (bcMap Ω C ι) (bcMap Ω C κ) ''
        (spanOver R₁ (Prod.map (bcMap Ω Ω ι) (bcMap Ω Ω κ) '' S) : Set ((ι → Ω) × (κ → Ω)))) =
      spanOver RC (Prod.map (bcMap Ω C ι) (bcMap Ω C κ) '' S) := by sorry
