-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.locP_locP_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:46.975063+00:00
-- url     : https://prove2.me/submissions/51a1e4ab-804c-4e13-8a67-f01dcae3ea97

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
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
theorem _root_.solution (L : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.localization₂ p (Formalism.HermitianLatticesTheory.localization₂ p L) ≤ Formalism.HermitianLatticesTheory.localization₂ p L := by
  intro v hv
  obtain ⟨s, hs, hv⟩ := (mem_localization_iff p _ v).1 hv
  obtain ⟨t, ht, hv⟩ := (mem_localization_iff p L _).1 hv
  exact (mem_localization_iff p L v).2 ⟨t * s, p.primeCompl.mul_mem ht hs, by rw [mul_smul]; exact hv⟩
end PI.TermAttrConst.UnitaryGroupMassFormula
