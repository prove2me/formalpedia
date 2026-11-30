-- Prove2me | solution 1 for P2M_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_k__k__53385c9f3c08
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:48:01.571438+00:00
-- url     : https://prove2.me/submissions/1d8052a4-933b-4a38-80bc-e8f7da0817a1

import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafUnitRootPf
variable {R : Type} [CommRing R]
variable (q : ℕ) [NeZero q] (V : Scheme.{0}) (b : (Γ(V, ⊤))ˣ)
namespace LateralTheory.E.H2CurveOrder.LeafUnitRootPf
theorem _root_.solution : kφ q V b ≫ kψ q V b = (kπ q V b).appTop := by
  have hnat : kφ q V b ≫ (Scheme.ΓSpecIso (kA q V b)).inv =
      (Scheme.ΓSpecIso Γ(V, ⊤)).inv ≫ (Spec.map (kφ q V b)).appTop := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (Scheme.ΓSpecIso_naturality _).symm
  have hc : V.toSpecΓ.appTop ≫ (kπ q V b).appTop =
      (Spec.map (kφ q V b)).appTop ≫ (pullback.snd V.toSpecΓ (Spec.map (kφ q V b))).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, pullback.condition]
  rw [← Category.assoc, hnat, Category.assoc, ← hc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
end LateralTheory.E.H2CurveOrder.LeafUnitRootPf
