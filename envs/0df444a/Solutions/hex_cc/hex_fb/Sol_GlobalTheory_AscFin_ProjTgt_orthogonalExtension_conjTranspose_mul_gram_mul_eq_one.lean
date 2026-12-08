-- Prove2me | solution 1 for GlobalTheory.AscFin.ProjTgt.orthogonalExtension_conjTranspose_mul_gram_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:01:56.85919+00:00
-- url     : https://prove2.me/submissions/936ae4c7-abc7-4c26-a7f6-ad3e0e2de3a8

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
import Theorems.hex_9d.hex_ce.Thm_GlobalTheory_AscFin_ProjTgt_cT_eq_cT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.ProjTgt
variable {D : D7}
variable {A B B₀ : HSp D} {c ρ : ℕ} {ε : D.host.E}
namespace GlobalTheory.AscFin.ProjTgt
theorem _root_.solution (a : HermitianOrthogonalExtensionData A B c ε) : a.aᴴ * B.gram * a.a = antiDiagonalSignGramMatrix c ε := by
  rw [← cT_eq_cT]; exact a.gram
end GlobalTheory.AscFin.ProjTgt
