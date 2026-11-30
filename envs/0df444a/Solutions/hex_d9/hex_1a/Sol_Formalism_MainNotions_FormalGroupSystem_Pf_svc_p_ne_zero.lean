-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.svc_p_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:48:40.012258+00:00
-- url     : https://prove2.me/submissions/cb8d0eb8-0ab3-4409-8583-0d21f6e4beaf

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) : (p : G.O) ≠ 0 := by
  have hS := G.P.setting v
  haveI := hS.frac_alt
  have hW : (p : G.P.W v) ≠ 0 := hS.p_unif.ne_zero
  have hQ : (p : G.P.Qq v) ≠ 0 := by
    rw [← map_natCast (algebraMap (G.P.W v) (G.P.Qq v))]
    exact fun h0 => hW (IsFractionRing.injective (G.P.W v) (G.P.Qq v) (h0.trans (map_zero _).symm))
  have hK : (p : G.Kf) ≠ 0 := by
    rw [← map_natCast (G.P.ι v)]
    exact (map_ne_zero (G.P.ι v)).2 hQ
  intro h
  apply hK
  rw [← map_natCast (algebraMap G.O G.Kf), h, map_zero]
end Formalism.MainNotions.FormalGroupSystem.Pf
