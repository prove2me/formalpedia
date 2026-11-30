-- Prove2me | solution 1 for Formalism.L2.G.Pend.p_ne_zero_of_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:25:08.597823+00:00
-- url     : https://prove2.me/submissions/90406643-7b8a-4579-9c21-48b64d9612b7

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} (G : GAtP p)
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : Fin G.P.nV) : (p : G.O) ≠ 0 := by
  have hS := G.P.setting v
  haveI := hS.frac_alt
  intro h
  have hW : (p : G.P.W v) ≠ 0 := hS.p_unif.ne_zero
  apply hW
  have h1 : G.P.ι v (algebraMap (G.P.W v) (G.P.Qq v) (p : G.P.W v)) =
      algebraMap G.O G.Kf (G.P.j v (p : G.P.W v)) := hS.ι_comp _
  rw [map_natCast (G.P.j v), h, map_zero] at h1
  have h2 : algebraMap (G.P.W v) (G.P.Qq v) (p : G.P.W v) = 0 := (map_eq_zero_iff _ (G.P.ι v).injective).mp h1
  exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h2
end Formalism.L2.G.Pend
