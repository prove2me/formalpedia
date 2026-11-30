-- Prove2me | solution 1 for Formalism.L2.Pj.Par.coe_mem_of_pinField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:05:15.514604+00:00
-- url     : https://prove2.me/submissions/6c994b46-457c-4451-98fe-9e207f331a06

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.L2.Pj.Par
namespace Formalism.L2.Pj.Par
theorem _root_.solution {Q Q' : Par D} (h : Q.PinField) (h' : Q'.PinField) (a : 𝓞 Q.c.F) :
    ((a : Q.c.F) : ℂ) ∈ Q'.c.F := by
  have e1 := h a
  have e2 := h' (Q'.eO.symm (Q.eO a))
  rw [RingEquiv.apply_symm_apply] at e2
  rw [← e1, e2]
  exact SetLike.coe_mem _
end Formalism.L2.Pj.Par
