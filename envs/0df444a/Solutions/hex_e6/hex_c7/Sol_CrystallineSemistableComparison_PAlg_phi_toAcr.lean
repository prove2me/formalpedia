-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.phi_toAcr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:35.913622+00:00
-- url     : https://prove2.me/submissions/22a53280-f6e1-4d50-af78-5bcf9f45bd57

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_d8.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
import Theorems.hex_0e.hex_19.Thm_CrystallineSemistableComparison_PAlg_PdOk_acr_toAcr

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
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (n : ℕ) (x : A.W) : A.phi n (A.toAcr n x) = A.toAcr n (A.phiW x) := A.pdOk_frob.acr_toAcr n x
end CrystallineSemistableComparison.PAlg
