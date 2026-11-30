-- Prove2me | solution 1 for PI.NRCW.LP_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:27:46.347129+00:00
-- url     : https://prove2.me/submissions/bdc77d4d-aa77-4162-a1d2-5cc2c7d84056

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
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
theorem _root_.solution {L L' : Submodule (𝓞 D.host.E) (VS D).V} (f : (VS D).V →ₗ[D.host.E] (VS D).V)
    (hf : ∀ v ∈ L, f v ∈ L') {x : (VS D).V} (hx : x ∈ LP P L) : f x ∈ LP P L' := by
  obtain ⟨s, hs, h⟩ := (mem_LP P).mp hx
  refine (mem_LP P).mpr ⟨s, hs, ?_⟩
  rw [smul_eq_E, ← f.map_smul, ← smul_eq_E]
  exact hf _ h
end PI.NRCW
