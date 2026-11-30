-- Prove2me | solution 1 for GlobalTheory.SecTwist.iso_of_gen_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:01:58.194863+00:00
-- url     : https://prove2.me/submissions/93f672f2-3b0e-435d-a4ec-2b064dbd9653

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.SecTwist
theorem _root_.solution (L : LB X) (a b c : Y ⟶ X) (m n k : ℤ)
    (w : LB.Gen (LB.LinComb L (K := Fin 3) ![a, b, c] ![m, n, -k])) (hw : w.IsGen) :
    LBIso (LB.LinComb L (K := Fin 1) (fun _ => c) (fun _ => k)) (LB.LinComb L (K := Fin 2) ![a, b] ![m, n]) := by
  have le : ∀ p : (Fin 2 → L.ι) × (Fin 1 → L.ι), LB.wchart L ![a, b] p.1 ⊓ LB.wchart L (fun _ : Fin 1 => c) p.2 ≤
      LB.wchart L ![a, b, c] ![p.1 0, p.1 1, p.2 0] := fun p y hy => Set.mem_iInter.2 fun k => by
    fin_cases k
    exacts [Set.mem_iInter.1 hy.1 0, Set.mem_iInter.1 hy.1 1, Set.mem_iInter.1 hy.2 0]
  refine ⟨⟨fun p => res (le p) (w.s ![p.1 0, p.1 1, p.2 0])⟩, fun p q => unit_ext fun y hy => ?_⟩
  refine ((gm_res _ y _ hy _).trans ((gm_res _ y _ hy.1 _).trans (gen_trans hw (𝟙 Y) y (le p hy.1) (le q hy.2)))).trans
    (Eq.symm ((map_mul _ _ _).trans (congrArg₂ (· * ·) ((gm_div _ _ (𝟙 Y) y p q hy).trans ?_)
      ((gm_res _ y _ hy _).trans (gm_res _ y _ hy.2 _)))))
  refine (congrArg₂ (fun a b => a * b⁻¹) (gm_linComb L _ _ (𝟙 Y) y p.1 q.1 hy.1.1 hy.2.1)
    (gm_linComb L _ _ (𝟙 Y) y p.2 q.2 hy.1.2 hy.2.2)).trans ?_
  rw [trF, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_one, ← zpow_neg]
  rfl
end GlobalTheory.SecTwist
