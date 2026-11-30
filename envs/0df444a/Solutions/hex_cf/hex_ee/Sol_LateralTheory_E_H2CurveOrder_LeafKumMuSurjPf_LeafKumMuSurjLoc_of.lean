-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.LeafKumMuSurjLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:33:46.715619+00:00
-- url     : https://prove2.me/submissions/f4571418-73e0-4a95-8fba-3d3ac80070c6

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Theorems.hex_1d.hex_46.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_sec_res_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
theorem _root_.solution (hU' : LeafKumMuSurjUnit) (hR : LeafKumMuSurjRoot) : LeafKumMuSurjLoc := by
  intro q _ B _ hq κ hg U hU s hs
  obtain ⟨S, hS, h1⟩ := hU' q U s hs
  choose u hu1 hu2 using h1
  have hsub : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), Nonempty (Sx (sp B) 0 V) := fun V f =>
    ⟨((sp B).obj (op (SimplexCategory.mk 0))).map f.op hU.some⟩
  choose R hR1 hR2 using fun ⦃V : Scheme.{0}⦄ (f : V ⟶ U) (hf : S f) =>
    hR q B hq κ hg V (hsub f) (u f hf) (hu1 f hf)
  refine ⟨Sieve.bind S.arrows R, Scheme.etaleTopology.bind_covering hS hR1, ?_⟩
  rintro W h ⟨V, g, f, hf, hg', rfl⟩
  obtain ⟨t, ht⟩ := hR2 f hf g hg'
  exact ⟨t, by rw [ht, ← hu2 f hf]; exact sec_res_comp Gm g f s⟩
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
