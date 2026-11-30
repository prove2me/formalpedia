-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.IntR_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:55:45.829085+00:00
-- url     : https://prove2.me/submissions/c3ea65b7-5927-43fe-9ea2-c3c6d58aa943

import Definitions.hex_04.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
import Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {ι K : Type} [Field K] {R : Subring K} {f : MvPowerSeries ι K} (hf : IntR R f) : IntR R (-f) :=
  fun n => by rw [map_neg]; exact R.neg_mem (hf n)
end Formalism.MainNotions.FormalGroupSystem.Pf
