-- Prove2me | solution 1 for PI.NRCW.LP_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:32:44.975055+00:00
-- url     : https://prove2.me/submissions/ea18ef7c-22cd-4e9f-b15f-a2c0a93bbad4

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO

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
theorem _root_.solution {L : Submodule (𝓞 D.host.E) (VS D).V} {ι : Type*} (s : Finset ι) (f : ι → (VS D).V)
    (h : ∀ i ∈ s, f i ∈ LP P L) : ∑ i ∈ s, f i ∈ LP P L := Submodule.sum_mem _ h
end PI.NRCW
