-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:23:56.335428+00:00
-- url     : https://prove2.me/submissions/b0ef3ecc-6d6b-41a1-a155-f84841feb099

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Theorems.hex_d7.hex_e5.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_locP_le
import Theorems.hex_8b.hex_6c.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_localization_iff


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
theorem _root_.solution {L : Submodule (𝓞 E) S.V} {s : 𝓞 E} (hs : s ∈ p.primeCompl) {v : S.V}
    (h : s • v ∈ Formalism.HermitianLatticesTheory.localization₂ p L) : v ∈ Formalism.HermitianLatticesTheory.localization₂ p L :=
  locP_locP_le p L ((mem_localization_iff p _ v).2 ⟨s, hs, h⟩)
end PI.TermAttrConst.UnitaryGroupMassFormula
