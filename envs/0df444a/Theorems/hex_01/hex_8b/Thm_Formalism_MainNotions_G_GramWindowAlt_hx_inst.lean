-- Prove2me | Theorems.hex_01.hex_8b.Thm_Formalism_MainNotions_G_GramWindowAlt_hx_inst
-- name    : Formalism.MainNotions.G.GramWindowAlt.hx_inst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T13:10:38.958825+00:00
-- url     : https://prove2.me/theorems/018b7fc0-e277-5e98-befa-9f4f812af319
-- title:
--   Gram Window Alt: hx inst
-- statement:
--   The Gram Window Alt construction uses the hx inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/InitialPointNumericBound.lean#L94-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/InitialPointNumericBound.lean#L94-L107

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.GramWindowAlt.hx_inst (hS : SegFacts C0 CE1 CE2 X) :
    (x0N X.p (aBig X) X.r (2 * X.s + 1) (X.S C0 CE1 CE2).t : ℝ) + lgN X.p (aBig X) X.r ≤ kapS X := by sorry
