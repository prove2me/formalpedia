-- Prove2me | Theorems.hex_15.hex_e9.Thm_ReciprocityTheory_MultiplicativeHeights_TorusLexOrder_torus_parseval
-- name    : ReciprocityTheory.MultiplicativeHeights.TorusLexOrder.torus_parseval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:02:49.329512+00:00
-- url     : https://prove2.me/theorems/15e9ef29-ea43-584f-bfed-63e91f4364e5
-- title:
--   Torus Lex Order: torus parseval
-- statement:
--   The Torus Lex Order construction uses the torus parseval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusLexC.lean#L47-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusLexC.lean#L47-L74

import Definitions.hex_1a.hex_81.Def_ReciprocityTheory_SemistableReduction_TorusLexB
import Definitions.hex_0a.hex_3d.Def_ReciprocityTheory_SemistableReduction_TorusLexC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.TorusLexOrder
open MeasureTheory ComplexConjugate

theorem ReciprocityTheory.MultiplicativeHeights.TorusLexOrder.torus_parseval {ι : Type} [Fintype ι] (f : MvPolynomial ι ℂ) :
    ∫ θ, ‖MvPolynomial.eval (torusPoint θ) f‖ ^ 2 ∂(torusProb ι) =
      ∑ s ∈ f.support, ‖f.coeff s‖ ^ 2 := by sorry
