-- Prove2me | Theorems.hex_20.hex_89.Thm_CrystallineSemistableComparison_PAlg_mapAcr_phi
-- name    : CrystallineSemistableComparison.PAlg.mapAcr_phi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:26.806033+00:00
-- url     : https://prove2.me/theorems/20897317-827d-5dd6-948e-60b40ada6f05
-- title:
--   PAlg: map Acr phi
-- statement:
--   The PAlg construction uses the map Acr phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/MapUgAlgebraMap.lean#L358-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/MapUgAlgebraMap.lean#L358-L364

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_d8.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
open CrystallineSemistableComparison.PAlg
variable (A B C : PAlg l)
variable {A B C}
variable (A)
variable {A}

theorem CrystallineSemistableComparison.PAlg.mapAcr_phi (f : A ⟶ B) (n : ℕ) (x : A.Acr n) : mapAcr f n (A.phi n x) = B.phi n (mapAcr f n x) := by sorry
