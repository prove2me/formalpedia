-- Prove2me | Theorems.hex_19.hex_1d.Thm_PositivityTheory_CW_SlopeLimitConstant_Dw_sub
-- name    : PositivityTheory.CW.SlopeLimitConstant.Dw_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:29.350257+00:00
-- url     : https://prove2.me/theorems/191dbf1e-9fb7-5ef7-809c-4fe8ecbfd729
-- title:
--   Slope Limit Constant: Dw sub
-- statement:
--   The Slope Limit Constant construction uses the Dw sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/TendstoPiZero.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/TendstoPiZero.lean#L56-L62

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_19.hex_e2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_TendstoPiZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped Topology
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.SlopeLimitConstant
variable {n : ℕ}

theorem PositivityTheory.CW.SlopeLimitConstant.Dw_sub {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Mx n → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) {l : List (Mx n)} (hl : ∀ X ∈ l, X ∈ lieSet ε) {x y : H}
    (hx : Sm ε σ x) (hy : Sm ε σ y) : Dw σ l (x - y) = Dw σ l x - Dw σ l y := by sorry
