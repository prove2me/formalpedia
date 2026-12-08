-- Prove2me | solution 1 for GlobalTheory.BiTransfer.isBiTheta_iff_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T03:58:01.847556+00:00
-- url     : https://prove2.me/submissions/1f0fa5db-7d6b-4daf-9193-1747d259ede9

import Mathlib
import Definitions.hex_39.hex_16.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsBiSmooth
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_f7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBiThetaIffJoin
import Theorems.hex_bd.hex_82.Thm_GlobalTheory_BiTransfer_isThetaFunO_join
import Theorems.hex_2f.hex_ff.Thm_GlobalTheory_BiTransfer_isBiTheta_of_join
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.SeeSaw GlobalTheory.ChiGrid GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BiTransfer
variable {D : D7}
variable {W A A' : HSp D} (d : OrthDec W A (negSp A')) (S : HSp D)
variable {S} {ψ : AddChar (AF D.host.F) ℂ} {C : WO A S → WO S A' → ℂ}
namespace GlobalTheory.BiTransfer
theorem _root_.solution : IsBiTheta ψ A S A' C ↔ IsThetaFunO ψ W S (join d S C) :=
  ⟨isThetaFunO_join d, isBiTheta_of_join d⟩
end GlobalTheory.BiTransfer
