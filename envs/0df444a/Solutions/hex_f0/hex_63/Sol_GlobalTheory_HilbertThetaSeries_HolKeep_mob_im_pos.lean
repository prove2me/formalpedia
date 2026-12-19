-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.HolKeep.mob_im_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T14:24:40.092024+00:00
-- url     : https://prove2.me/submissions/c775c211-a4fe-4684-b16d-fc80080f36de

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_ea.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertHolomorphicUnnormalizedSlashOfPos
import Theorems.hex_bc.hex_c7.Thm_GlobalTheory_HilbertThetaSeries_HolKeep_cmp_det
import Theorems.hex_8e.hex_1a.Thm_Formalism_BranchingDeterminantCap_GoodDualLattice_denom
import Theorems.hex_66.hex_95.Thm_Formalism_DivisionValues_GluingInclusion_denom
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_0b.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_denom
import Theorems.hex_81.hex_12.Thm_Formalism_MainNotions_Pf14_num
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_d7.hex_6b.Thm_GlobalTheory_GeoGraft_Keeps_num
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_NormSum_RepAt_denom
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_26.hex_95.Thm_PIW_AdelClassFin_DictGen_denom
import Theorems.hex_d1.hex_4d.Thm_UpperTheory_MUQ_num


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.HolKeep
open UpperHalfPlane hiding I
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.HolKeep
theorem _root_.solution {h : GL (Fin 2) (InfinitePlace F → ℝ)} (hh : Pos h) {z} (hz : z ∈ U F) (v) :
    0 < (mob h z v).im := by
  have hd : 0 < ((cmp v h).det : ℝ) := by
    rw [cmp_det]
    exact hh v
  have hzv : 0 < (z v).im := hz v
  show 0 < (num (cmp v h) (z v) / denom (cmp v h) (z v)).im
  rw [moebius_im]
  exact div_pos (mul_pos hd hzv) (normSq_denom_pos _ hzv.ne')
end GlobalTheory.HilbertThetaSeries.HolKeep
