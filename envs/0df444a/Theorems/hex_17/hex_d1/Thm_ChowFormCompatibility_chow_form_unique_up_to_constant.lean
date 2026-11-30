-- Prove2me | Theorems.hex_17.hex_d1.Thm_ChowFormCompatibility_chow_form_unique_up_to_constant
-- name    : ChowFormCompatibility.chow_form_unique_up_to_constant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:31:48.410288+00:00
-- url     : https://prove2.me/theorems/17d18d6a-4ca3-5335-b9a5-eb3a0cb3184e
-- title:
--   Chow Form Compatibility: chow form unique up to constant
-- statement:
--   The Chow Form Compatibility construction uses the chow form unique up to constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/ChowFormUniqueUpToConstant.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/ChowFormUniqueUpToConstant.lean#L8-L15

import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_fb.hex_56.Def_Development_WeilBound_CoreStatements_NefModelVolumes_ChowFormUniqueUpToConstant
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

theorem ChowFormCompatibility.chow_form_unique_up_to_constant : ∀ (k : Type) [Field k] (N B : ℕ) (I : Ideal (MvPolynomial (Fin N) k)) (f g : MvPolynomial (Fin B × Fin N) k), GroundTheory.Heights₂.Heights.IsChowForm I B f → GroundTheory.Heights₂.Heights.IsChowForm I B g → ∃ c : k, c ≠ 0 ∧ g = C c * f := by sorry
