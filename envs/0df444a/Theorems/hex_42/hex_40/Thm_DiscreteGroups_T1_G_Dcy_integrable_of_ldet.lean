-- Prove2me | Theorems.hex_42.hex_40.Thm_DiscreteGroups_T1_G_Dcy_integrable_of_ldet
-- name    : DiscreteGroups.T1.G.Dcy.integrable_of_ldet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:07:34.532319+00:00
-- url     : https://prove2.me/theorems/424059b9-0910-5426-98e6-c3e04ea74bce
-- title:
--   Dcy: integrable of ldet
-- statement:
--   The Dcy construction uses the integrable of ldet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L57-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L57-L71

import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.Dcy
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.Dcy.integrable_of_ldet (hn : 1 ≤ n) (D : Dom E n 0) (F : H E n 0 → ℂ) (hF : Continuous F) (R K : ℝ)
    (h0 : ∀ x, R < |ldet x| → F x = 0) (hK : ∀ x, |ldet x| ≤ R → ‖F x‖ ≤ K) : Integrable F D.ν := by sorry
