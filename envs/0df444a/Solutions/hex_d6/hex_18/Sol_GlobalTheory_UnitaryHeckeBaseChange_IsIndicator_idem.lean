-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.IsIndicator.idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:55:24.694289+00:00
-- url     : https://prove2.me/submissions/88f9e96d-cd11-4c26-83f4-2e5d3271a43e

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_c6.hex_7a.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_unique
import Theorems.hex_34.hex_9d.Thm_GlobalTheory_UnitaryHeckeBaseChange_fst_mul
import Theorems.hex_50.hex_23.Thm_GlobalTheory_UnitaryHeckeBaseChange_ev_mul
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnitaryHeckeBaseChange
namespace IsIndicator
theorem _root_.solution {S : Set (HeightOneSpectrum (𝓞 E))} {a : AdeleRing (𝓞 E) E}
    (ha : IsIndicator S a) : a * a = a :=
  IsIndicator.unique ⟨by rw [fst_mul, ha.1, zero_mul], fun Q hQ => by rw [ev_mul, ha.2.1 Q hQ, one_mul],
    fun Q hQ => by rw [ev_mul, ha.2.2 Q hQ, zero_mul]⟩ ha
end IsIndicator
end GlobalTheory.UnitaryHeckeBaseChange
