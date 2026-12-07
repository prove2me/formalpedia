-- Prove2me | solution 1 for GlobalTheory.AdjointPair.dagger_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:01:44.480155+00:00
-- url     : https://prove2.me/submissions/3c887086-06b6-4e8a-8431-a71e0c4fe87e

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
import Definitions.hex_d9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenberg
import Theorems.hex_5d.hex_be.Thm_GlobalTheory_MixModel_rat_conjTranspose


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
theorem _root_.solution (S T : HSp D) (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    dagger S T (rat γ) = rat (S.gram⁻¹ * (γᴴ * T.gram)) := by
  rw [rat_mul, rat_mul, rat_conjTranspose]; rfl
end GlobalTheory.AdjointPair
