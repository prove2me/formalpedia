-- Prove2me | solution 1 for Formalism.L2.Pj.Par.F_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:44.285464+00:00
-- url     : https://prove2.me/submissions/440b4f1b-b7c3-4150-9089-488c40a4c60a

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Theorems.hex_95.hex_32.Thm_Formalism_L2_Pj_Par_F_le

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
theorem _root_.solution {Q Q' : Par D} (h : Q.PinField) (h' : Q'.PinField) : Q.c.F = Q'.c.F :=
  le_antisymm (F_le h h') (F_le h' h)
end Formalism.L2.Pj.Par
