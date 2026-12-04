-- Prove2me | solution 1 for GlobalTheory.MomT.PtMoments.continuous_pairN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:14:06.245336+00:00
-- url     : https://prove2.me/submissions/51935f11-647e-40b0-96bf-f54e3c7c4b5f

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRational
import Definitions.hex_93.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MonomialEqSumJet
import Definitions.hex_c0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExistsStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsLocallyConstantToZModPow
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_7d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespondStatement
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Theorems.hex_1e.hex_63.Thm_GlobalTheory_MomT_PtMoments_continuous_zc
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_0a.hex_26.Thm_GlobalTheory_CharVal_MaxV_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_18.hex_3c.Thm_GlobalTheory_ThetaConj_CjF_mul
import Theorems.hex_89.hex_d2.Thm_GlobalTheory_ThetaConj_Comm_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.PtMoments
variable {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
namespace GlobalTheory.MomT.PtMoments
theorem _root_.solution {D : D7} {N N' r : ℕ} (Ω : ℂ_[p]) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
    (y : Matrix (Fin N') (Fin N) D.host.E) : Continuous (TaylorLogMetric.pairN D lam Ω b y) :=
  continuous_const.mul (continuous_finset_sum _ fun i _ => (continuous_zc.comp (continuous_apply i)).mul continuous_const)
end GlobalTheory.MomT.PtMoments
