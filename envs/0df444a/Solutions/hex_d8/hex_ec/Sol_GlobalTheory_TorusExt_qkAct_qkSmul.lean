-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkAct_qkSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:21:15.29915+00:00
-- url     : https://prove2.me/submissions/c924dbac-1bfe-431f-aae6-a17ae5465a1f

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_25.hex_d9.Thm_GlobalTheory_TorusExt_qkAct_iff
import Theorems.hex_e1.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qk_equiv_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
namespace GlobalTheory.TorusExt
theorem _root_.solution (a : O) (p : QkPt D F k) : QkAct oa a p (qkSmul hB hG oa a p) :=
  (qkAct_iff hB hG oa _ _ _).2 (qk_equiv_refl hB _)
end GlobalTheory.TorusExt
