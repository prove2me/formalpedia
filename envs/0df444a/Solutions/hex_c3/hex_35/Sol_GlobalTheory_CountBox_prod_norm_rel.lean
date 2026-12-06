-- Prove2me | solution 1 for GlobalTheory.CountBox.prod_norm_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:35:08.098853+00:00
-- url     : https://prove2.me/submissions/148fe224-1427-4e2c-b989-1d5fd3976829

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_fc.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormIdealElementsFiniteCount
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.CountBox
namespace GlobalTheory.CountBox
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (hF : NumberField.IsTotallyReal F) (c : E) :
    ∏ w : InfinitePlace F, w (Algebra.norm F c) = ((|Algebra.norm ℚ c| : ℚ) : ℝ) := by
  have h := InfinitePlace.prod_eq_abs_norm (Algebra.norm F c)
  rw [Algebra.norm_norm] at h
  rw [← h]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [InfinitePlace.mult, if_pos (hF.isReal w), pow_one]
end GlobalTheory.CountBox
