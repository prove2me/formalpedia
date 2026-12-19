-- Prove2me | solution 1 for UpperTheory.Gal.InertialTypesAlt.G.locTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T03:21:37.591125+00:00
-- url     : https://prove2.me/submissions/202b4c62-07cc-4d51-87e9-65db4f057be4

import Definitions.hex_c2.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_MatchPowAlt
import Definitions.hex_8f.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocFlath
import Definitions.hex_db.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_IsLocCompTwistFills
import Definitions.hex_3b.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_LocTw
import Theorems.hex_ed.hex_bc.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IsSphEig_twist
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_5d.hex_56.Thm_GlobalTheory_CuspRep_LocUniq_isLocComp_unique
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_Published_KawamataViehweg_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_ae.Thm_PositivityTheory_RSHS_LocalComponentTwist_isLocComp_twist
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open Formalism.L2.Host UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
open UpperTheory.Gal.InertialTypesAlt.G
namespace UpperTheory.Gal.InertialTypesAlt.G
theorem _root_.solution :
    UpperTheory.Gal.InertialTypesAlt.G.LocTw := by
  intro K _ _ _ n _ π χ v τ hτ
  have h' : (π.twist χ).IsLocComp v (τ.twist (CuspSub.locDet n χ v) (CuspSub.isOpen_ker_locDet χ v)) :=
    PositivityTheory.RSHS.LocalComponentTwist.isLocComp_twist π χ hτ
  refine ⟨⟨_, h'⟩, fun τ₁ h₁ => ?_⟩
  obtain ⟨e⟩ := GlobalTheory.CuspRep.LocUniq.isLocComp_unique (π.twist χ) v _ τ₁ h' h₁
  refine ⟨e.toLinearEquiv, fun g x => ?_⟩
  exact LinearMap.congr_fun (e.isIntertwining' g) x
end UpperTheory.Gal.InertialTypesAlt.G
