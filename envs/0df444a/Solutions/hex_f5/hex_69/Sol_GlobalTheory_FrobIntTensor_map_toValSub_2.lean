-- Prove2me | solution 2 for GlobalTheory.FrobIntTensor.map_toValSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:55.658617+00:00
-- url     : https://prove2.me/submissions/31be0633-98d9-47e6-a02a-13fe4aa1218b

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_ea.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittMatrixCoeffMemOfFrobenius
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_6b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal Matrix
open GlobalTheory GlobalTheory.FrobIntTensor
variable (l : ℕ) [Fact l.Prime]
theorem solution (x : Ainf l) :
    WittVector.map (valSub l).subtype (WittVector.map (toValSub l) x) = inclW l x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
