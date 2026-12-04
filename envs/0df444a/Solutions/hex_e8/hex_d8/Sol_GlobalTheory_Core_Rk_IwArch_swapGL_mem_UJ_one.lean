-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IwArch.swapGL_mem_UJ_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:02:22.452999+00:00
-- url     : https://prove2.me/submissions/adfc6378-dd9e-4170-b49d-2cb8cfa7a524

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Theorems.hex_35.hex_29.Thm_GlobalTheory_Core_Rk_IwArch_cT_swapMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open Matrix Formalism.UG GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IwArch
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)
namespace GlobalTheory.Core.Rk.IwArch
theorem _root_.solution (σ : A →+* A) (ε : n → Bool) : swapGL (A := A) e ε ∈ UJ σ (1 : Matrix ι ι A) := by
  show cT σ (swapMat e ε) * 1 * swapMat e ε = 1
  rw [cT_swapMat, Matrix.mul_one, swapMat_mul_self]
end GlobalTheory.Core.Rk.IwArch
