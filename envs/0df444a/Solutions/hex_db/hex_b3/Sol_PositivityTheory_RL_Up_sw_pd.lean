-- Prove2me | solution 1 for PositivityTheory.RL.Up.sw_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:53:16.339694+00:00
-- url     : https://prove2.me/submissions/2198122f-da87-4813-a45b-e199a2443c7b

import Mathlib
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_52.hex_55.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical Real
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Complex MvPolynomial
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {P Q R S : ℕ}
namespace PositivityTheory.RL.Up
theorem _root_.solution (a : Ix P Q) (b : Ix R S) (p : Pol R S P Q) : sw P Q R S (pderiv (b, a) p) = pderiv (a, b) (sw P Q R S p) :=
  (pderiv_rename (Equiv.prodComm _ _).injective (b, a) p).symm
end PositivityTheory.RL.Up
