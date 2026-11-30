-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.cToUg_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:51.678082+00:00
-- url     : https://prove2.me/submissions/8b31d5a6-5a3a-46c3-aeff-6fb535077141

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_3c.hex_bd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GalOCOkToOC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
namespace PAlg
theorem _root_.solution (A : PAlg l) (x : OC l) : A.cToUg x = algebraMap A.U A.Ug (A.oC x) := by
  have e : (IsPerfectoidField.awayEquiv (K := ℂ_[l]) l).symm (x : ℂ_[l]) = algebraMap _ _ x :=
    (IsPerfectoidField.awayEquiv (K := ℂ_[l]) l).symm.commutes x
  rw [PAlg.cToUg, RingHom.comp_apply, RingHom.coe_coe, e]
  exact IsLocalization.lift_eq _ x
end PAlg
end CrystallineSemistableComparison
