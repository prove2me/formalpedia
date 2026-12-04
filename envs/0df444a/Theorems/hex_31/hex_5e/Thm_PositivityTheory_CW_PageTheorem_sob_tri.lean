-- Prove2me | Theorems.hex_31.hex_5e.Thm_PositivityTheory_CW_PageTheorem_sob_tri
-- name    : PositivityTheory.CW.PageTheorem.sob_tri
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:41.054215+00:00
-- url     : https://prove2.me/theorems/315e09af-0a01-58af-85c7-989efb952487
-- title:
--   Page Theorem: sob tri
-- statement:
--   The Page Theorem construction uses the sob tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L43-L49

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_d2.hex_45.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined Filter Topology
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.PageTheorem
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem PositivityTheory.CW.PageTheorem.sob_tri (hσ : IsURepOn (UJset ε) σ) (S : List (List (Mx n))) (hS : Words (lieSet ε) S) {a b c : H}
    (ha : Sm ε σ a) (hb : Sm ε σ b) (hc : Sm ε σ c) :
    sobNorm σ S (a - c) ≤ sobNorm σ S (a - b) + sobNorm σ S (b - c) := by sorry
