-- Prove2me | solution 1 for GlobalTheory.Unf.TransvDec.ext_colM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:22:32.533484+00:00
-- url     : https://prove2.me/submissions/940dfb0b-02f6-425c-9400-b410f0c2eee1

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_78.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryTransvectionEqLeviUnipotentProduct
import Theorems.hex_e5.hex_4d.Thm_GlobalTheory_Unf_TransvDec_colM_mulVec
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.TransvDec
open GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
variable {D : D7}
namespace GlobalTheory.Unf.TransvDec
theorem _root_.solution {m n : ℕ} {M N : Mx D m n} (h : ∀ y : Fin n → AE D, M ⬝ colM y = N ⬝ colM y) : M = N := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have := h (Pi.single i 1)
  rw [← colM_mulVec, ← colM_mulVec] at this
  exact funext fun k => congrFun (congrFun this k) 0
end GlobalTheory.Unf.TransvDec
