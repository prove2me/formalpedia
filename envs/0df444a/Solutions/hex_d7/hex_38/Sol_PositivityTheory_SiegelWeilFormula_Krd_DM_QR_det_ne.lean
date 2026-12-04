-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.DM.QR_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:55:21.381213+00:00
-- url     : https://prove2.me/submissions/ef94b090-45de-49c6-8df9-80e048efb581

import Definitions.hex_b1.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseC
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Theorems.hex_67.hex_8d.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_orthogonal_form_mul_transpose
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.Krd.DM
theorem _root_.solution (K : Type) [Field K] (ε : ℤˣ) : (QR K n ε).det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det (orthogonal_form_mul_transpose (n := n) K ε)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this
end PositivityTheory.SiegelWeilFormula.Krd.DM
