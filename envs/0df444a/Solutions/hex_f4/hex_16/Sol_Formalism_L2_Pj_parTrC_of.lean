-- Prove2me | solution 1 for Formalism.L2.Pj.parTrC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:03.116331+00:00
-- url     : https://prove2.me/submissions/5e2da720-a3ad-4f59-81ba-f87e203c42a2

import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Theorems.hex_d2.hex_41.Thm_Formalism_L2_Pj_canon_eqs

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
namespace Formalism.L2.Pj
theorem _root_.solution (hm : ModTr D) : ParTrC D := by
  intro T T' h h' hc hc' hb j hj
  obtain ⟨e1, e2, e3, e4, e5⟩ := canon_eqs h h' hc hc' hb j hj
  exact hm T T' h h' j hj e1 e2 e3 e4 e5
end Formalism.L2.Pj
