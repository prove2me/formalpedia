-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.pb_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:16:57.820942+00:00
-- url     : https://prove2.me/submissions/6b3805d0-3927-4a76-b155-40ff28440ffc

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_AmpleLocal_pb_apply
import Theorems.hex_d5.hex_74.Thm_GlobalTheory_AmpleLocal_stalkMap_gs
import Theorems.hex_64.hex_88.Thm_GlobalTheory_AmpleLocal_cst_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (h : Y ⟶ Z) (p : Z ⟶ X) (r : Γ(X, ⊤)) : pb h (cst p r) = cst (h ≫ p) r := by
  funext y
  rw [pb_apply, cst_apply, cst_apply, stalkMap_gs h p y ⊤ trivial]
end GlobalTheory.AmpleLocal
