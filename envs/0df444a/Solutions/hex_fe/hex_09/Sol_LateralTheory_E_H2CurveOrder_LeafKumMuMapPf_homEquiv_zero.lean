-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.homEquiv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:35:01.896849+00:00
-- url     : https://prove2.me/submissions/430e2935-5feb-4977-b359-1b72c22e2dc1

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Theorems.hex_08.hex_e0.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuMapPf_wr_zero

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
    (adjW q).homEquiv X Y 0 = 0 := by
  have h : (0 : ((Functor.whiskeringRight _ _ _).obj (rs q)).obj X ⟶ Y) =
      ((Functor.whiskeringRight _ _ _).obj (rs q)).map (0 : X ⟶ X) ≫ 0 := by rw [wr_zero, zero_comp]
  rw [h, Adjunction.homEquiv_naturality_left, zero_comp]
end LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
