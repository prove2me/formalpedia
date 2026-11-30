-- Prove2me | Theorems.hex_36.hex_ad.Thm_Formalism_IndefR_Fin_U1_loc_of
-- name    : Formalism.IndefR.Fin.U1.loc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:39.034551+00:00
-- url     : https://prove2.me/theorems/36adbb15-d545-57eb-8e17-8f6142164a4b
-- title:
--   U1: loc of
-- statement:
--   The U1 construction uses the loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CircleEqOneOfRePos.lean#L60-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CircleEqOneOfRePos.lean#L60-L87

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

theorem Formalism.IndefR.Fin.U1.loc_of (Δ a b p0 r0 : K) (hN : nrm Δ p0 r0 ≠ 0) (hA : cAq Δ a b p0 r0 = 1) (hB : cBq Δ a b p0 r0 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ p r : K, ‖p - p0‖ < η → ‖r - r0‖ < η →
      nrm Δ p r ≠ 0 ∧ ‖cAq Δ a b p r - 1‖ < ε ∧ ‖cBq Δ a b p r‖ < ε := by sorry
