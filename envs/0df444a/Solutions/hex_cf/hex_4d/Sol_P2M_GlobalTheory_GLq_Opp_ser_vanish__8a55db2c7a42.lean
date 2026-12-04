-- Prove2me | solution 1 for P2M_GlobalTheory_GLq_Opp_ser_vanish__8a55db2c7a42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:54:07.623501+00:00
-- url     : https://prove2.me/submissions/b616c074-41ea-41f0-9c9b-f00b52df1a53

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituentStatement
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
import Theorems.hex_03.hex_06.Thm_GlobalTheory_GLq_Opp_eN_comm
import Theorems.hex_90.hex_30.Thm_GlobalTheory_GLq_Opp_commute_map
import Theorems.hex_b8.hex_31.Thm_GlobalTheory_GLq_Opp_commute_AB
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_GLq_Opp_ser_vanish
import Theorems.hex_79.hex_27.Thm_GlobalTheory_T_harishChandraSeriesCentralIdempotent_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Opp
variable {g : ℕ} [Fact g.Prime] {k l n : ℕ}
open MonoidAlgebra
namespace GlobalTheory.GLq.Opp
theorem _root_.solution (L : LabelDatum g) (h5 : 5 ≤ g) (hG : Green) (σ : Fin k ⊕ Fin l ≃ Fin n)
    (f f₁ f₂ : (ZMod g)[X]) (hf : f ≠ f₁ * f₂) :
    eSerC L n f * mapDomainAlgHom ℂ ℂ (inB σ) (eSerC L l f₂) * mapDomainAlgHom ℂ ℂ (inA σ) (eSerC L k f₁) *
      eN g σ = 0 := by
  have cA : Commute (eN g σ) (mapDomainAlgHom ℂ ℂ (inA σ) (eSerC L k f₁)) :=
    commute_map (inA σ) (eN g σ) (fun x c => eN_comm σ x 1 c) _
  have cB : Commute (eN g σ) (mapDomainAlgHom ℂ ℂ (inB σ) (eSerC L l f₂)) :=
    commute_map (inB σ) (eN g σ) (fun x c => eN_comm σ 1 x c) _
  rw [mul_assoc, mul_assoc, (GlobalTheory.T.harishChandraSeriesCentralIdempotent_laws g L h5 hG n).2.1, ← mul_assoc, ← (commute_AB σ _ _).eq,
    ← (cA.mul_right cB).eq, ← mul_assoc]
  exact ser_vanish L h5 hG σ f f₁ f₂ hf
end GlobalTheory.GLq.Opp
