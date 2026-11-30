-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.locP_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:24:02.166298+00:00
-- url     : https://prove2.me/submissions/87ed8636-e912-4c1b-8ed9-1fcdbcc77855

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Theorems.hex_8d.hex_67.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_mono
import Theorems.hex_d7.hex_e5.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_locP_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (p : Ideal (𝓞 E)) [p.IsPrime]
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {L L' : Submodule (𝓞 E) S.V} (h : L ≤ Formalism.HermitianLatticesTheory.localization₂ p L') :
    Formalism.HermitianLatticesTheory.localization₂ p L ≤ Formalism.HermitianLatticesTheory.localization₂ p L' :=
  (locP_mono p h).trans (locP_locP_le p L')
end PI.TermAttrConst.UnitaryGroupMassFormula
