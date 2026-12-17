-- Prove2me | solution 1 for GlobalTheory.TorRef.StepCheck.isTame_resInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:15:26.784004+00:00
-- url     : https://prove2.me/submissions/744bf607-30ee-434b-886d-05f422f5024a

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormAtIdOfIsMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.StepCheck
variable {O : Type} [CommRing O]
namespace GlobalTheory.TorRef.StepCheck
theorem _root_.solution [Module.Finite ℤ O] {φ : InvFun ℤ} (h : IsTame φ) : IsTame (resInt O φ) :=
  ⟨fun _ _ _ => h.1 _ _ _, fun _ _ => h.2 _ _⟩
end GlobalTheory.TorRef.StepCheck
