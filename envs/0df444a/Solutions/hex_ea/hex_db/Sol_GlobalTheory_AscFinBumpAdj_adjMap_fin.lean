-- Prove2me | solution 1 for GlobalTheory.AscFinBumpAdj.adjMap_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:58:50.182914+00:00
-- url     : https://prove2.me/submissions/c82bd99e-c1d7-46ea-8d5f-f18a500b9f24

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
import Definitions.hex_89.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdelicBumpPeriodicUnderAdjointLattice
import Theorems.hex_d7.hex_68.Thm_GlobalTheory_AscFinBumpAdj_adj_fin
import Theorems.hex_b8.hex_ab.Thm_GlobalTheory_AscFinBumpAdj_smul_fin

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
theorem _root_.solution {y : Mx D S.rank σ} (h : y.map (infPart D) = 0) : (adjMap S σ y).map (infPart D) = 0 :=
  smul_fin _ (by rw [Matrix.map_mul, adj_fin h, Matrix.zero_mul])
end GlobalTheory.AscFinBumpAdj
