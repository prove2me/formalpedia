-- Prove2me | solution 1 for CoverDenseAlt.idx_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:15.85632+00:00
-- url     : https://prove2.me/submissions/354cec6f-04e0-4be2-9ce4-13b679be66e2

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
namespace CoverDenseAlt
theorem _root_.solution {N F G : Submodule R M} (h1 : N ≤ F) (h2 : F ≤ G) : idx N F * idx F G = idx N G :=
  AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2
end CoverDenseAlt
