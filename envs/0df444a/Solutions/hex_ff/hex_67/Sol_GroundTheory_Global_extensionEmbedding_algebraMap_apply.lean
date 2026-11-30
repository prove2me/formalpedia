-- Prove2me | solution 1 for GroundTheory.Global.extensionEmbedding_algebraMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:38:55.394794+00:00
-- url     : https://prove2.me/submissions/72f8ac4b-c9a5-483c-b5b8-0741a99778e1

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (k : K) (w : InfinitePlace K) :
    extensionEmbedding w (algebraMap K (InfiniteAdeleRing K) k w) = w.embedding k := by
  simp [InfiniteAdeleRing.algebraMap_apply]
end GroundTheory.Global
