-- Prove2me | Theorems.hex_3a.hex_1b.Thm_Formalism_IndefR_Fin_U1_loc_near
-- name    : Formalism.IndefR.Fin.U1.loc_near
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:34.845282+00:00
-- url     : https://prove2.me/theorems/3a1b4f5a-99d1-5149-91ba-b201bc0b3ad4
-- title:
--   U1: loc near
-- statement:
--   The U1 construction uses the loc near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CircleEqOneOfRePos.lean#L89-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CircleEqOneOfRePos.lean#L89-L108

import Definitions.hex_eb.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSplitIdem
import Definitions.hex_2c.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CircleEqOneOfRePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {K : Type*} [NormedField K]

theorem Formalism.IndefR.Fin.U1.loc_near (Δ a b : K) (h2 : (2 : K) ≠ 0) (hΔ : Δ ≠ 0) (hab : a * a - Δ * (b * b) = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p0 r0 : K, ∃ η > 0, ∀ p r : K, ‖p - p0‖ < η → ‖r - r0‖ < η →
      nrm Δ p r ≠ 0 ∧ ‖cAq Δ a b p r - 1‖ < ε ∧ ‖cBq Δ a b p r‖ < ε := by sorry
