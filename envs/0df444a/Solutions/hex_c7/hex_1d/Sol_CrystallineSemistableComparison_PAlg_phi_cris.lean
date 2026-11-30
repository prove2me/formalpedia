-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.phi_cris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:33.426753+00:00
-- url     : https://prove2.me/submissions/568f19f6-8b87-4e40-92a0-47e93c306795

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
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (n : ℕ) (a : Acris l) : A.phi n (A.cris n a) = A.cris n (ACris.phi ℂ_[l] l a) :=
  A.pdOk_frob.acr_cris A.frob_comp_s (ACris.phiZero ℂ_[l] l) (fun y => RingHom.congr_fun (f := ACris.phiAway ℂ_[l] l)
    (awayW_ext fun x => by rw [ACris.phiAway_algebraMap, awayW_algebraMap, wmap_frobenius]) y.1) n a
end CrystallineSemistableComparison.PAlg
