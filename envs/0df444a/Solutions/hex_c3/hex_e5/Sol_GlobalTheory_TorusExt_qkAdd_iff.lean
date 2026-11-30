-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkAdd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:46:49.698138+00:00
-- url     : https://prove2.me/submissions/c7c1201f-0aa1-4d52-ba48-d80828881ed7

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_TorusExt_qk_ext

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
namespace GlobalTheory.TorusExt
theorem _root_.solution (p p' p'' : QkPt D F k) : QkAdd p p' p'' ↔ QkPt.Equiv D F (qkAdd hB p p') p'' :=
  ⟨fun ⟨q, hy, hg, he⟩ => (qk_ext hy ((isAdd_iff_eq _ _ _).1 hg) : q = qkAdd hB p p') ▸ he,
    fun h => ⟨_, rfl, (isAdd_iff_eq _ _ _).2 rfl, h⟩⟩
end GlobalTheory.TorusExt
