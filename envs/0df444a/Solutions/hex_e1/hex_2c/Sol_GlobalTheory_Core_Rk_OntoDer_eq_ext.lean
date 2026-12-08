-- Prove2me | solution 1 for GlobalTheory.Core.Rk.OntoDer.eq_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:58:18.715268+00:00
-- url     : https://prove2.me/submissions/bd7fed08-a2d9-4596-a374-5602625861e2

import Mathlib
import Definitions.hex_5c.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SchwartzBruhatMixedFamilies
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_58.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatAdelicMatrixContinuousLeMajorantStatement
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSummableBoundSchwartzMajorantRationalTransStatement
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatAdelicMatrixClosedDerivLinearAddStatement
import Definitions.hex_7e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtHeisenbergThetaSeries
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.OntoDer
variable {D : D7}
namespace GlobalTheory.Core.Rk.OntoDer
theorem _root_.solution (A B : HSp D) (w : WO (dblSp A) B) :
    w = (dblDec A).extX B (HMul.hMul w (dblDec A).jX) + (dblDec A).extY B (HMul.hMul w (dblDec A).jY) := by
  have h0 : HMul.hMul (dblDec A).j0 (dblDec A).p0 = (0 : Mx D (dblSp A).rank (dblSp A).rank) := by
    ext i j
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => Fin.elim0 k
  have h := (dblDec A).sum_eq_one
  rw [h0, add_zero] at h
  rw [HypDec.extX_apply, HypDec.extY_apply, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, h, Matrix.mul_one]
end GlobalTheory.Core.Rk.OntoDer
