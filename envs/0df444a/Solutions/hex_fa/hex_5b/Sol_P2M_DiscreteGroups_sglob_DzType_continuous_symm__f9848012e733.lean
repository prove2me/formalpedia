-- Prove2me | solution 1 for P2M_DiscreteGroups_sglob_DzType_continuous_symm__f9848012e733
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:24.86728+00:00
-- url     : https://prove2.me/submissions/25da12a8-d90a-4451-baf7-ef1d4f9d6488

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_fa.hex_7f.Def_GroundTheory_LocalFields_LocalFourierPadic
import Definitions.hex_4d.hex_0b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsEqMulShiftToCircle
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ}
    [Fact g.Prime] (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) : Continuous i.symm := by
  have ho : IsOpenMap i :=
    AddMonoidHom.isOpenMap_of_sigmaCompact i.toRingHom.toAddMonoidHom i.surjective hi
  exact (i.toEquiv.toHomeomorphOfContinuousOpen hi ho).symm.continuous
end DiscreteGroups.sglob.DzType
