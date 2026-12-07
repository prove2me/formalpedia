-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.G3.TensorComplP.finite_over
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:02:37.391342+00:00
-- url     : https://prove2.me/submissions/f8003802-4eac-4659-a221-4bafdf85ad64

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_fb.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PTensorCompl
import Theorems.hex_0f.hex_ae.Thm_GlobalTheory_HilbertRecip_finite_over
import Theorems.hex_25.hex_91.Thm_CompanionTheory_Rg_BcB_G3_TensorComplP_finite_over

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.TensorComplP
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (v : HeightOneSpectrum (𝓞 F))
theorem _root_.solution : {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 F) = v}.Finite := by
  first
  | exact CompanionTheory.Rg.BcB.G3.TensorComplP.finite_over
  | (intros; exact CompanionTheory.Rg.BcB.G3.TensorComplP.finite_over)
  | (apply CompanionTheory.Rg.BcB.G3.TensorComplP.finite_over <;> first | assumption | infer_instance)
