-- Prove2me | solution 1 for GlobalTheory.ThK.InfBUnip.locOpInf_rho_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T12:37:38.895814+00:00
-- url     : https://prove2.me/submissions/d1dcd2fd-ce72-4768-be9c-7b57114a4307

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTripleStatement
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulSumEqZeroOfPureTensorFunctionZero
import Definitions.hex_37.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompact
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBSecond
import Theorems.hex_07.hex_15.Thm_GlobalTheory_ThK_InfBUnip_rho_add_of_form
import Theorems.hex_2a.hex_4f.Thm_GlobalTheory_ThK_InfBUnip_hTens_line
import Theorems.hex_80.hex_3a.Thm_GlobalTheory_ThK_InfBUnip_iso_adelic
import Theorems.hex_2f.hex_46.Thm_GlobalTheory_ThK_InfBUnip_partInf_vecMulVec
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_f1.hex_46.Thm_GlobalTheory_ThK_eq_of_tens_inf
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_ThK_exists_rest_inf
import Theorems.hex_e4.hex_e8.Thm_GlobalTheory_ThK_locOpInf_rho
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InfBUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.InfBUnip
theorem _root_.solution {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) {ψ : AddChar (AF F) ℂ}
    (hψ : IsStd ψ) {w : Fin d → E} (hw : form σ W.J w w = 0) (p p' : Fin n → AE F E) (f : SInf F (Fin n × Fin d)) :
    locOpInf (M.co.rho ψ (partInf F (Matrix.vecMulVec (p + p') (incV F w)))) f =
      locOpInf (M.co.rho ψ (partInf F (Matrix.vecMulVec p (incV F w))))
        (locOpInf (M.co.rho ψ (partInf F (Matrix.vecMulVec p' (incV F w)))) f) := by
  obtain ⟨r, h0, hr⟩ := exists_rest_inf F (Fin n × Fin d)
  refine DFunLike.coe_injective (eq_of_tens_inf h0 (hr f).1 ?_)
  rw [← (locOpInf_rho M.co hψ _ _).1 r (hr _), ← (locOpInf_rho M.co hψ _ _).1 r (hr _),
    ← (locOpInf_rho M.co hψ _ _).1 r (hr _), ← rho_add_of_form]
  · rw [Matrix.add_vecMulVec, partInf, smul_add]
    rfl
  · rw [partInf_vecMulVec, partInf_vecMulVec, symp, hTens_line _ _ _ _ (iso_adelic hw), mul_zero, map_zero]
end GlobalTheory.ThK.InfBUnip
