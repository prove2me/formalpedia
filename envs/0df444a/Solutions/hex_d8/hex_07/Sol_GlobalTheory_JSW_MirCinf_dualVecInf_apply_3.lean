-- Prove2me | solution 3 for GlobalTheory.JSW.MirCinf.dualVecInf_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:56.282894+00:00
-- url     : https://prove2.me/submissions/3d862ed8-bac5-430f-bd5e-4a4a8db3ab11

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_54.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKerOpRowFreqColGL
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSum
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelOperatorRowFrequencyColumnTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem solution (ζ : (Fin n → Cinf E) →L[ℝ] ℝ) (j : Fin n) (w : InfinitePlace E) :
    dualVecInf E n ζ j w = (-(ζ (unitVecInf j w 1) : ℂ) + Complex.I * (ζ (unitVecInf j w Complex.I) : ℂ)) / 2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
