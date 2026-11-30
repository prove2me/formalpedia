-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.homEquiv_symm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:37:01.578185+00:00
-- url     : https://prove2.me/submissions/c7d56add-6894-4e50-8135-1666eecafae5

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Theorems.hex_fe.hex_09.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuMapPf_homEquiv_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
variable (q : ℕ) [NeZero q]
namespace LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
theorem _root_.solution {X : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))} {Y : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} ℤ)} :
    ((adjW q).homEquiv X Y).symm 0 = 0 := by
  rw [← homEquiv_zero q, Equiv.symm_apply_apply]
end LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
