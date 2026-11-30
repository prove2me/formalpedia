-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.sec_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:52:02.79041+00:00
-- url     : https://prove2.me/submissions/560bdb5e-816e-4eda-8fdf-8aaaed2e4267

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
theorem _root_.solution (q : ℕ) (i : ℤ) {W V : Scheme.{0}} (h : W ⟶ V) (x : (twF q i).obj Γ(V, ⊤)) :
    Sec.res h (ofRings.sec (twF q i) V x) = ofRings.sec (twF q i) W ((twF q i).map (Scheme.Γ.map h.op) x) := by
  unfold Sec.res ofRings.sec
  erw [← ModuleCat.comp_apply, ← NatTrans.naturality, ConcreteCategory.comp_apply]
end LateralTheory.E.LocFormPf
