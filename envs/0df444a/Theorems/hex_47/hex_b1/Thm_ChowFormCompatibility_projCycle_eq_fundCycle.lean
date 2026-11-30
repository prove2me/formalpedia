-- Prove2me | Theorems.hex_47.hex_b1.Thm_ChowFormCompatibility_projCycle_eq_fundCycle
-- name    : ChowFormCompatibility.projCycle_eq_fundCycle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:17:40.307361+00:00
-- url     : https://prove2.me/theorems/47b13410-787d-4423-9680-f0f214900d41
-- title:
--   Chow Form Compatibility: proj Cycle eq fund Cycle
-- statement:
--   The Chow Form Compatibility construction uses the proj Cycle eq fund Cycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/HyperplaneSectionDivCycle.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/HyperplaneSectionDivCycle.lean#L8-L20

import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_85.hex_be.Def_Development_WeilBound_CoreStatements_NefModelVolumes_HyperplaneSectionDivCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open ChowFormCompatibility

theorem ChowFormCompatibility.projCycle_eq_fundCycle {k : Type} [Field k] {N : ℕ} (J : Ideal (MvPolynomial (Fin N) k)) :
    GlobalTheory.ChowHt.projCycle J = GroundTheory.Heights₂.Heights.fundCycle J := by sorry
