-- Prove2me | solution 1 for PI.NRCW.smul_mem_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:28:36.755005+00:00
-- url     : https://prove2.me/submissions/d792ad42-b24e-40c1-9d0a-1d3bed2a18ac

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Theorems.hex_8a.hex_46.Thm_PI_NRCW_mul_not_mem_P
import Theorems.hex_9b.hex_88.Thm_PI_NRCW_mem_LP
import Theorems.hex_a6.hex_4f.Thm_PI_NRCW_smul_eq_E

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
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (P : HeightOneSpectrum (𝓞 D.host.E))
namespace PI.NRCW
theorem _root_.solution {L : Submodule (𝓞 D.host.E) (VS D).V} {c : D.host.E} (hc : IntP P c) {x : (VS D).V}
    (hx : x ∈ LP P L) : c • x ∈ LP P L := by
  obtain ⟨s, hs, o, ho⟩ := hc
  obtain ⟨t, ht, h⟩ := (mem_LP P).mp hx
  refine (mem_LP P).mpr ⟨s * t, mul_not_mem_P P hs ht, ?_⟩
  have : (s * t) • (c • x) = o • (t • x) := by
    rw [smul_eq_E, smul_eq_E o, smul_eq_E t, smul_smul, smul_smul, ← ho]
    push_cast
    ring_nf
  rw [this]
  exact L.smul_mem o h
end PI.NRCW
