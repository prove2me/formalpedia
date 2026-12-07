-- Prove2me | solution 1 for GlobalTheory.SourceUnip.symplO_iso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:11:18.507566+00:00
-- url     : https://prove2.me/submissions/9333fa92-df74-4985-a02d-92cf0ae2283b

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_0d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicMeanChangesByScalarOfTrivialActionStatement
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Definitions.hex_7f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalStabiliserScalesRestriction
import Theorems.hex_03.hex_60.Thm_GlobalTheory_SourceUnip_hO_iso
import Theorems.hex_6c.hex_ba.Thm_GlobalTheory_MixModel_symplO_eq
import Theorems.hex_44.hex_21.Thm_GlobalTheory_ThetaCoefficient_symplO_eq
import Theorems.hex_35.hex_fa.Thm_GlobalTheory_ThetaSquare_symplO_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SourceUnip
open GlobalTheory.MixModel GlobalTheory.UnipMean
variable {D : D7} {V V' W : HSp D} {r : ℕ}
namespace GlobalTheory.SourceUnip
theorem _root_.solution (C : Matrix (Fin V.rank) (Fin r) D.host.E) {x : WO V W} (hx : x ⬝ rat C = 0)
    (y : Mx D W.rank r) : symplO V W x (y ⬝ rat (Cᴴ * V.gram)) = 0 := by
  rw [symplO_eq, hO_iso, hx, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero, mul_zero, map_zero]
end GlobalTheory.SourceUnip
