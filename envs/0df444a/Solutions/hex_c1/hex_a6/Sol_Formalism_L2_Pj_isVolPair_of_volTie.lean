-- Prove2me | solution 1 for Formalism.L2.Pj.isVolPair_of_volTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:32.692018+00:00
-- url     : https://prove2.me/submissions/d181b8fe-a805-49b7-a49d-31d6a1327ad4

import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.Pj
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (h : VolTieG D) (V : HSp D) (hs : V.SigOK) : VolPairEx V := by
  obtain ⟨⟨μ, hμ⟩, hall⟩ := h V hs
  obtain ⟨⟨𝓕, h𝓕⟩, _⟩ := hall μ hμ
  exact ⟨(μ, 𝓕), hμ, h𝓕⟩
end Formalism.L2.Pj
