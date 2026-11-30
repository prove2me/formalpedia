-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.tqis.cone_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:41:47.920349+00:00
-- url     : https://prove2.me/submissions/79be08b3-d2a1-4436-a8bd-1913d04f47e1

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
import Theorems.hex_3d.hex_89.Thm_LateralTheory_EtaleFoundations_conePf_isTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations.tqis
theorem _root_.solution : LateralTheory.EtaleFoundations.tqis.cone := by
  intro R _ I I' J T T' τ τ' f u hτ hτ' hc
  exact ⟨LateralTheory.EtaleFoundations.conePf.σ τ τ' f u hc, LateralTheory.EtaleFoundations.conePf.isTensor τ τ' f u hc hτ hτ'⟩
end LateralTheory.EtaleFoundations.tqis
