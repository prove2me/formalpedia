-- Prove2me | Theorems.hex_16.hex_e8.Thm_PositivityTheory_CW_PageTheorem_sob_comm
-- name    : PositivityTheory.CW.PageTheorem.sob_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:27.917179+00:00
-- url     : https://prove2.me/theorems/16e872bc-8510-5f60-9a1e-7b6b2bb87f03
-- title:
--   Page Theorem: sob comm
-- statement:
--   The Page Theorem construction uses the sob comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L37-L41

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

theorem PositivityTheory.CW.PageTheorem.sob_comm (hσ : IsURepOn (UJset ε) σ) (S : List (List (Mx n))) (hS : Words (lieSet ε) S) {a b : H}
    (ha : Sm ε σ a) (hb : Sm ε σ b) : sobNorm σ S (a - b) = sobNorm σ S (b - a) := by sorry
