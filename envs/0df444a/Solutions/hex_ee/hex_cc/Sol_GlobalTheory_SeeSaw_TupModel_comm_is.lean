-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TupModel.comm_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:41:31.176087+00:00
-- url     : https://prove2.me/submissions/6263af69-7912-4bc4-acaf-09ffcd0110fb

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepVanOfStepX
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_ea.hex_3e.Thm_GlobalTheory_QuotZero_bes_haar_inv
import Theorems.hex_8f.hex_9e.Thm_GlobalTheory_QuotZero_jac_haar_inv
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TupModel
variable {D : D7} {u : D.what₂.Word}
variable (d : Dat D u) (hb : d.Base)
namespace GlobalTheory.SeeSaw.TupModel
theorem _root_.solution (hT : CoCpt D.sp.X') (hg : GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.NodeGap D)
    (hs : GlobalTheory.ChainOnto.ForStep D fun _ _ s s' p => GlobalTheory.Core.Mi.ItSpans s.M s'.M p.It) : (comm d hb).Is where
  std := hb.com.std
  inf := hb.com.inf
  x := hb.x
  cpt := hT
  μf j := (exists_haar_fin _).choose_spec
  ρJ j ρ h := (exists_haar_sub _ _ (GlobalTheory.QuotZero.jac_haar_inv ((d.jac j ρ h).lev (d.x (j + 1)).vol)).1).choose_spec
  ρB j ρ h := (exists_haar_sub _ _ (GlobalTheory.QuotZero.bes_haar_inv ((d.bes j ρ h).lev (d.x j).vol)).1).choose_spec
  span j h := hs hg d.c hb.com j (by omega) _ _ (hb.st j (by omega)) (hb.st _ h) (d.p j) (hb.p j h)
  spanT j h := hs hg d.c hb.com (j + 1) (by omega) _ _ (hb.st _ (by omega))
    (by rw [show j + 1 + 1 = D.R.m from h]; exact hb.top) (d.pT j h)
    (by rw [show j + 1 + 1 = D.R.m from h]; exact hb.pT j h)
end GlobalTheory.SeeSaw.TupModel
