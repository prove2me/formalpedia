-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecCochReduce_map_map_int_98b3a3667647
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:31:25.482532+00:00
-- url     : https://prove2.me/submissions/5e63d55b-5a96-401e-abfb-4cc7ce46ca34

import Mathlib
import Definitions.hex_c8.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecCochReduce
import Definitions.hex_de.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecCochReduce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SecCochReduce
theorem _root_.solution {K : Type} {ι : K → Type} (p : ℕ) (f : MRing ι) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (MvPolynomial.map (Int.castRingHom ℤ) f) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) f := by
  rw [MvPolynomial.map_map]
  congr 1
end SecCochReduce
end GroundTheory.Heights₂.Heights.HilbertSamuel
