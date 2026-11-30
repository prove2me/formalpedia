-- Prove2me | solution 1 for GlobalTheory.CatH.DSq.face_face_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:44:57.686879+00:00
-- url     : https://prove2.me/submissions/cad3a2e5-1ac4-40dc-913e-bea4b531c2a0

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory
universe v u
open GlobalTheory GlobalTheory.CatH GlobalTheory.CatH.DSq
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{0} R)
namespace GlobalTheory.CatH.DSq
theorem _root_.solution {n : ℕ} (s : ComposableArrows C (n + 2)) (f : Cn F n) (j : Fin (n + 3)) (i : Fin (n + 2)) :
    (F.map (toLast j s)).hom ((F.map (toLast i (face j s))).hom (f (face i (face j s)))) =
      term F s f (j.succAbove ∘ i.succAbove)
        ((Fin.strictMono_succAbove j).monotone.comp (Fin.strictMono_succAbove i).monotone) := by
  have e : toLast i (face j s) ≫ toLast j s =
      s.map (homOfLE (Fin.le_last (j.succAbove (i.succAbove (Fin.last n))))) := by
    change s.map _ ≫ s.map _ = _
    rw [← s.map_comp]; rfl
  rw [← ModuleCat.comp_apply, ← F.map_comp, e]
  rfl
end GlobalTheory.CatH.DSq
