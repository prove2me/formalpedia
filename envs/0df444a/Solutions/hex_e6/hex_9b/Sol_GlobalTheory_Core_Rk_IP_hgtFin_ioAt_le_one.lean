-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IP.hgtFin_ioAt_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:23:06.195673+00:00
-- url     : https://prove2.me/submissions/ddd3637c-b00e-4022-980e-c01a6f17e721

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_85.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingleMemLocalLatticeCompletionStatement
import Definitions.hex_2d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBoundAbsLocalLatticeCompletionEntriesStatement
import Definitions.hex_2f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelHeightFinitePlaceDoublingEmbeddingLeOne
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_34.hex_09.Thm_GlobalTheory_Core_Rk_HgtFin_hgtFin_ioH_le_one
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_Doubling_gram_hdbl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IP
theorem solution : ∀ (D : D7) (A : HSp D) (L : Lat A), IsSelfDualC A L → ∀ (v : FinPl D) (y : Gv A v), hgtFin D.sp.cm.sig (dblSp A).gram L v (ioAt A v y) ≤ 1 := by
  intro D A L hL v y
  haveI := hL.1
  exact GlobalTheory.Core.Rk.HgtFin.hgtFin_ioH_le_one (isCMExt_host D) (gram_hdbl A) L v y
