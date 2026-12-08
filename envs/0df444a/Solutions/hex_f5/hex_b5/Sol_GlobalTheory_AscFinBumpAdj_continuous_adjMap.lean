-- Prove2me | solution 1 for GlobalTheory.AscFinBumpAdj.continuous_adjMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:58:42.810859+00:00
-- url     : https://prove2.me/submissions/30413671-2b12-4be8-ae70-4b4c9c14b089

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
import Definitions.hex_89.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdelicBumpPeriodicUnderAdjointLattice
import Theorems.hex_ab.hex_0e.Thm_GlobalTheory_AscFinBumpAdj_continuous_smul_mx
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_MixModel_continuous_adj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFinBumpAdj
variable {D : D7}
variable (S : HSp D) (σ : ℕ)
namespace GlobalTheory.AscFinBumpAdj
theorem _root_.solution : Continuous (adjMap S σ) :=
  continuous_smul_mx _ (f := fun y : Mx D S.rank σ => (adj y ⬝ gA S : Mx D σ S.rank))
    (continuous_adj.matrix_mul continuous_const)
end GlobalTheory.AscFinBumpAdj
