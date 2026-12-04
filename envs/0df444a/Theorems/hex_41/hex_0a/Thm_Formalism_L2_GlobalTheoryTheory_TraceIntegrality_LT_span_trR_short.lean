-- Prove2me | Theorems.hex_41.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_span_trR_short
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.span_trR_short
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:26:05.69829+00:00
-- url     : https://prove2.me/theorems/410aff3a-212a-5b67-b230-1db1800ab80f
-- title:
--   LT: span tr R short
-- statement:
--   The LT construction uses the span tr R short property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTMain.lean#L103-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTMain.lean#L103-L144

import Definitions.hex_0e.hex_42.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTSpan
import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.span_trR_short (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK)
    (hpos : S.IsPosDef) (q : ℕ) (hq : q ≠ 0) (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L)
    (hLT : LatT S q L) :
    ∃ r : ℕ, r ≤ 2 * finrank ℚ E * S.rank ∧
      Submodule.span E {x | x ∈ L ∧ trR (S.hT x x) ≤ (3 * ((r : ℝ) / 2 /
        Real.sqrt ((finrank ℚ E : ℝ) * ((q : ℝ) * ((discr E).natAbs : ℝ) ^ 2) ^ (-(1 / (finrank ℚ E : ℝ))))
          + 1)) ^ 2} = ⊤ := by sorry
