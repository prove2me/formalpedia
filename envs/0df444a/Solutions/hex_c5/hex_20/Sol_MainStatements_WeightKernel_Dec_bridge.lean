-- Prove2me | solution 1 for MainStatements.WeightKernel.Dec.bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:47:54.076483+00:00
-- url     : https://prove2.me/submissions/02bce8a2-32b7-4ca5-80d0-8ea07f674898

import Definitions.hex_2d.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_Variation
import Definitions.hex_4d.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_DBridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain Matrix
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.RapidDecay GlobalTheory.CompanionTheory.RegInt
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.TruncKer GlobalTheory.Cusp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.Dec
namespace MainStatements.WeightKernel.Dec
theorem _root_.solution : Bridge := by
  intro D V r X Y hW j
  rw [NA_frameFlag]
  rfl
end MainStatements.WeightKernel.Dec
