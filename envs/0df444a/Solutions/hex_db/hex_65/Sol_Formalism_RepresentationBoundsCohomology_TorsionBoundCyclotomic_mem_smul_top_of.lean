-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mem_smul_top_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:02:49.287137+00:00
-- url     : https://prove2.me/submissions/6336a9c5-6d7b-4820-84df-4a2682707436

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
variable {As : Type} [CommRing As] {r : ℕ}
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution (J : Ideal As) (v : Fin r → As) (h : ∀ j, v j ∈ J) :
    v ∈ J • (⊤ : Submodule As (Fin r → As)) := by
  have hv : v = ∑ j, v j • (Pi.single j (1 : As) : Fin r → As) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (h j) trivial
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
