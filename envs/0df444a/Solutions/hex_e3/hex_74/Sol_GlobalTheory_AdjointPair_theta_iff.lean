-- Prove2me | solution 1 for GlobalTheory.AdjointPair.theta_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:05:18.511303+00:00
-- url     : https://prove2.me/submissions/0b0aa51c-3608-4c85-96a7-0391f8915a0b

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
import Definitions.hex_d9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenberg
import Theorems.hex_69.hex_e5.Thm_GlobalTheory_AdjointPair_theta_fwd
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ContDiff
open GlobalTheory GlobalTheory.AdjointPair
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger
variable {D : D7}
namespace GlobalTheory.AdjointPair
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hn : ∀ a, ‖ψ a‖ = 1) (S T : HSp D) (f : WO S T → ℂ) :
    IsThetaFunO ψ T S (cj (dagger T S) f) ↔ IsThetaFunO ψ S T f := by
  refine ⟨fun h => ?_, theta_fwd ψ hn S T⟩
  have := theta_fwd ψ hn T S h
  rwa [cj_cj (dagger T S) (dagger S T) (dagger_dagger S T)] at this
end GlobalTheory.AdjointPair
