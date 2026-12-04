-- Prove2me | solution 1 for GlobalTheory.GeoGraft.Keeps.mjH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:07:23.459165+00:00
-- url     : https://prove2.me/submissions/be14492e-02cb-4ed3-91b6-ad221a4d8a95

import Mathlib
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeoTiedPGraft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo NumberField
open GlobalTheory GlobalTheory.GeoGraft
variable {D : D7}
namespace GlobalTheory.GeoGraft
namespace Keeps
theorem _root_.solution {X X₀ : DivX D} (h : Keeps X X₀) : X.MjH = X₀.MjH ∧ HEq X.jM X₀.jM := by
  obtain ⟨_, _, _, rfl⟩ := h; exact ⟨rfl, HEq.rfl⟩
end Keeps
end GlobalTheory.GeoGraft
