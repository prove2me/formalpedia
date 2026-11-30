-- Prove2me | solution 1 for LateralTheory.E.H1MultiplicativeGroup.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:18.585851+00:00
-- url     : https://prove2.me/submissions/f620a479-e13d-4199-a38d-188e33a3834e

import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
import Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
import Theorems.hex_eb.hex_b8.Thm_LateralTheory_E_H1MultiplicativeGroup_kerH_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H1MultiplicativeGroup
attribute [instance] Cov.cr Cov.alg Cov.et Cov.ff
namespace LateralTheory.E.H1MultiplicativeGroup
theorem _root_.solution (hK : LeafKill) (hT : LeafTriv) (hR : LeafRefine) (hD : LeafDesc) : LateralTheory.E.LeafKumCut.EtaleFirstCohomologyMultiplicativeGroupPicard := by
  intro hH A _
  obtain ⟨e, he⟩ := hD hH A
  choose U hU using hK hH A
  have key : ∀ (x : H ℤ (sp A) Gm 1) (V : Cov A) (hV : x ∈ kerH A V),
      (e V ⟨x, hV⟩ : Additive (CommRing.Pic A)) = e (U x) ⟨x, hU x⟩ := by
    intro x V hV
    obtain ⟨W, ⟨g1⟩, ⟨g2⟩⟩ := hR A V (U x)
    rw [he V W g1 x hV (kerH_mono A V W g1 hV), he (U x) W g2 x (hU x) (kerH_mono A (U x) W g2 (hU x))]
  let f : H ℤ (sp A) Gm 1 →+ Additive (CommRing.Pic A) :=
    { toFun := fun x => e (U x) ⟨x, hU x⟩
      map_zero' := by
        have h0 : (⟨0, hU 0⟩ : kerH A (U 0)) = 0 := rfl
        rw [h0, map_zero]
        rfl
      map_add' := fun x y => by
        show (e (U (x + y)) ⟨x + y, hU _⟩ : Additive (CommRing.Pic A)) = e (U x) ⟨x, hU x⟩ + e (U y) ⟨y, hU y⟩
        obtain ⟨W, ⟨g1⟩, ⟨g2⟩⟩ := hR A (U x) (U y)
        have hx := kerH_mono A _ W g1 (hU x)
        have hy := kerH_mono A _ W g2 (hU y)
        rw [← key x W hx, ← key y W hy, ← key (x + y) W (add_mem hx hy), ← AddSubgroup.coe_add, ← map_add]
        rfl }
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x y h
    obtain ⟨W, ⟨g1⟩, ⟨g2⟩⟩ := hR A (U x) (U y)
    have hx := kerH_mono A _ W g1 (hU x)
    have hy := kerH_mono A _ W g2 (hU y)
    have h' : e W ⟨x, hx⟩ = e W ⟨y, hy⟩ := Subtype.ext (by rw [key x W hx, key y W hy]; exact h)
    exact congrArg Subtype.val ((e W).injective h')
  · intro c
    obtain ⟨V, hV⟩ := hT A c
    obtain ⟨⟨x, hx⟩, hxe⟩ := (e V).surjective ⟨c, hV⟩
    refine ⟨x, ?_⟩
    show (e (U x) ⟨x, hU x⟩ : Additive (CommRing.Pic A)) = c
    rw [← key x V hx, hxe]
end LateralTheory.E.H1MultiplicativeGroup
