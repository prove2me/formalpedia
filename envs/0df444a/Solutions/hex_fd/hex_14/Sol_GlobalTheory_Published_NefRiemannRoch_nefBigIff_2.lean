-- Prove2me | solution 2 for GlobalTheory.Published.NefRiemannRoch.nefBigIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:42.764848+00:00
-- url     : https://prove2.me/submissions/705ec5aa-ab97-4281-9e98-ec803205f687

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Published_NefRiemannRoch_isBig_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
namespace NefRiemannRoch
theorem _root_.solution (h : NefRiemannRoch) : NefBigIff :=
  fun _ _ _ _ _ _ _ hp hD _ hL => h.isBig_iff hp hD hL
end NefRiemannRoch
end GlobalTheory.Published
