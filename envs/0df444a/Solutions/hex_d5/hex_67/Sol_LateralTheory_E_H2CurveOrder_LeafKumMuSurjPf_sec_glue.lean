-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.sec_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:44.674401+00:00
-- url     : https://prove2.me/submissions/74ad2a54-3e61-42c4-924d-44fec9fbd03b

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Theorems.hex_18.hex_2b.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_isSheaf_types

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
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) {U : Scheme.{0}} (S : Sieve U) (hS : S ∈ Scheme.etaleTopology U)
    (t : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f → Sec F V)
    (ht : ∀ ⦃W V : Scheme.{0}⦄ (g : W ⟶ V) (f : V ⟶ U) (hf : S f), t (g ≫ f) (S.downward_closed hf g) = Sec.res g (t f hf)) :
    ∃ a : Sec F U, ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U) (hf : S f), Sec.res f a = t f hf := by
  let x : Presieve.FamilyOfElements (F.obj ⋙ forget _) S.arrows := fun _ f hf => t f hf
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W f g hf
    exact ht g f hf
  exact ⟨((isSheaf_types F) S hS).amalgamate x hx, fun V f hf => ((isSheaf_types F) S hS).valid_glue hx f hf⟩
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
