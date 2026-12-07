-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.G3.BaseFrameP.phi_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:09:29.305624+00:00
-- url     : https://prove2.me/submissions/ec454744-0b3c-42b1-ac87-9d0aff22bbbf

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_0f.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PBaseFrame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3e.hex_d3.Thm_CompanionTheory_Rg_BcB_G3_BaseFrameP_phi_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.BaseFrameP
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) (n : ℕ) :
    (GlobalTheory.Tw.Phi n R).map p = GlobalTheory.Tw.Phi n S := by
  first
  | exact (CompanionTheory.Rg.BcB.G3.BaseFrameP.phi_map p n)
  | (intros; exact (CompanionTheory.Rg.BcB.G3.BaseFrameP.phi_map p n))
  | (apply CompanionTheory.Rg.BcB.G3.BaseFrameP.phi_map <;> first | assumption | infer_instance)
