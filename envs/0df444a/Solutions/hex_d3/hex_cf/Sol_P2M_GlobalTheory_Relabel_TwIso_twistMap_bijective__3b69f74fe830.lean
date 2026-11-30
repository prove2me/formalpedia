-- Prove2me | solution 1 for P2M_GlobalTheory_Relabel_TwIso_twistMap_bijective__3b69f74fe830
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:07.74942+00:00
-- url     : https://prove2.me/submissions/b0ee338f-097f-45c2-bc03-423c94cf75e6

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_c3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistIsoTorsionRepresentativeMulEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
noncomputable section
open GlobalTheory GlobalTheory.Relabel GlobalTheory.Relabel.TwIso
variable {O : Type} [CommRing O] {N N' : NumD O} {k : ℕ} (β : N.Form k) (u : Oˣ)
namespace GlobalTheory.Relabel.TwIso
theorem _root_.solution (r : Oˣ) (y : N.X) : Function.Bijective (twP β u r y) := by
  constructor
  · intro g g' h
    have hb : g.b = g'.b := congrArg (fun x => x.b) h
    have hs : ∀ z, g.s z * r ^ β.be y z = g'.s z * r ^ β.be y z :=
      fun z => congrFun (congrArg (fun x => x.s) h) z
    exact NumD.Gt.ext hb (funext fun z => mul_right_cancel (hs z))
  · intro h
    refine ⟨⟨h.b, fun z => h.s z * r⁻¹ ^ β.be y z,
      (N.twG β r⁻¹ ⟨h.b, h.s, h.mult⟩ (fun z => β.be y z) (fun _ _ => map_add _ _ _)).mult⟩, ?_⟩
    refine NumD.Gt.ext rfl (funext fun (z : N.X) => ?_)
    show h.s z * r⁻¹ ^ β.be y z * r ^ β.be y z = h.s z
    rw [inv_zpow, inv_mul_cancel_right]
end GlobalTheory.Relabel.TwIso
