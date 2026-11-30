-- Prove2me | solution 1 for Formalism.L2.NTheta.odd_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:15.143181+00:00
-- url     : https://prove2.me/submissions/ecf5503d-e1d8-497b-835f-426edc5b25a6

import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.NTheta
theorem _root_.solution (R : Ranks) : Odd R.r := by
  obtain ⟨a, ha⟩ := R.k_even
  obtain ⟨c, hc⟩ := R.m_even
  have hk5 := R.m_add_three_le_k
  refine ⟨a + c - 1, ?_⟩
  show R.k + R.m - 1 = 2 * (a + c - 1) + 1
  omega
end Formalism.L2.NTheta
