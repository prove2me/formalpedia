-- Prove2me | Theorems.hex_0e.hex_0b.Thm_CrystallineSemistableComparison_E_isUnit_gb
-- name    : CrystallineSemistableComparison.E.isUnit_gb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:38:57.485252+00:00
-- url     : https://prove2.me/theorems/0e0b2ac8-56c3-5585-8838-19368ae809e1
-- title:
--   E: is Unit gb
-- statement:
--   The E construction uses the is Unit gb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L34-L37

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC

theorem CrystallineSemistableComparison.E.isUnit_gb {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (M : Model l K) : IsUnit (l : Γ(gb M, ⊤)) := by sorry
